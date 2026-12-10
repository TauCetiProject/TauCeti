/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau
public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Similitude

/-!
# The double coset of `τ_{w,j}`

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers, `GU⁺ ⊆ GU` the monoid of those with integral inverse, `K(𝔑)` the principal
level of an ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`) and `K₀ ⊆ E` an imaginary
quadratic field. Let `w` be a split finite place of `E` with `𝔑` contained in neither `w` nor
`conj w`, in particular a safe place (`TauCeti.IsSafePlace.not_le`,
`TauCeti.IsSafePlace.not_le_conjPlace`), `ϖ` a uniformizer of `𝒪_w` with image `π` in `E_w`,
`j ≤ n`, and `c_w` the central scalar of `π` (`TauCeti.centralScalar`). For each `j`-dimensional
subspace `U` of `k_wⁿ` let `γ_U ∈ GL_n(E_w)` be the image of an integral `A` with `A B = ϖ 1` for
an integral `B` and `ker Ā = U`, and `g_U = c_w^{-j} j_w(γ_Uᵀ)`
(`TauCeti.heckeElement`).

* The cosets `g_U K(𝔑)` are distinct and their union is the double coset `K(𝔑) g_{w,j} K(𝔑)` of
  `g_{w,j} = c_w^{-j} j_w(η_jᵀ)`, `η_j = diag(π 1_j, 1_{n - j})`, which is contained in `GU⁺`
  (`TauCeti.heckeElement_minusculeDiag_mem_unitarySimilitudesPlus`). For `GL_n(𝒪_w)` the cosets
  `γ_Uᵀ GL_n(𝒪_w)` decompose `GL_n(𝒪_w) η_j GL_n(𝒪_w)`
  (`HeckeRing.GLn.isCosetSystem_minusculeDiag_transpose_reps`); `κ ↦ (κ_wᵀ)⁻¹` retracts `j_w`,
  maps `K(𝔑)` into `GL_n(𝒪_w)`, and the elements of `K(𝔑)` in its kernel commute with the image of
  `j_w` (`TauCeti.finiteAdelicUnitaryGroup.commute_dualOfSplitPlace_of_mem_ker_inf`), so `j_w`
  carries this decomposition to one of `K(𝔑) j_w(η_j) K(𝔑)`
  (`Subgroup.IsCosetSystem.map_of_retraction`), and the central `c_w^{-j}` translates it, as
  `η_jᵀ = η_j`.
* Hence the coset function `x K(𝔑) ↦ ∑_{g_U K(𝔑) = x K(𝔑)} 1` of
  `τ_{w,j} = ∑_{dim U = j} [g_U]` (`TauCeti.tauHecke`) on `GL_n(𝔸_f) ⧸ K(𝔑)` is the indicator of
  the image of `K(𝔑) g_{w,j} K(𝔑)`: the function corresponding to the basis element of this double
  coset in the Hecke ring of the Hecke pair `(K(𝔑), GU⁺)`. On
  `K(𝔑)`-fixed vectors of a representation of `GL_n(𝔸_f)`, `τ_{w,j}` acts as the double coset
  operator of `K(𝔑) g_{w,j} K(𝔑)`, which is the action of that basis element.

The decomposition is for `GL_n` indexed by `Fin n`, as is `η_j` (`HeckeRing.GLn.minusculeDiag`).

## Main results

* `TauCeti.isCosetSystem_heckeElement`: the cosets `g_U K(𝔑)` are distinct and fill
  `K(𝔑) g_{w,j} K(𝔑)`; `TauCeti.isCosetSystem_heckeElement_tauHecke`: the same, indexed as the
  summands of `τ_{w,j}`.
* `TauCeti.doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus`:
  `K(𝔑) g_{w,j} K(𝔑) ⊆ GU⁺`.
* `TauCeti.coe_mapDomain_coeff_tauHecke`: the coset function of `τ_{w,j}` is the indicator of the
  image of `K(𝔑) g_{w,j} K(𝔑)` in `GL_n(𝔸_f) ⧸ K(𝔑)`.
* `Representation.asAlgebraHom_tauHecke_apply_eq_doubleCosetOperator`: on `K(𝔑)`-fixed vectors
  `τ_{w,j}` acts as the double coset operator of `K(𝔑) g_{w,j} K(𝔑)`.
* `Representation.asAlgebraHom_tauHecke_apply_eq_invariantsAction`: on `K(𝔑)`-fixed vectors
  `τ_{w,j}` acts as its basis element in the Hecke ring of `(K(𝔑), GU⁺)`
  (`HeckeCosetModule.invariantsAction`).

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.1.

## Attribution

The objects are those of `New.Variety.invHeckeIsogeny`, `New.Variety.heckeSum` and
`New.Variety.tauHecke` in `src/Lib/Shimura/HeckeTower/HeckeData.lean` and
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean). That project proves that
`τ_{w,j}` maps `K(𝔑)`-fixed vectors to `K(𝔑)`-fixed vectors
(`New.Variety.heckeSum_mem_heckeAlgebra`); the decomposition of the double coset is new here,
adapting the retraction argument of that proof.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField DoubleCoset
  TauCeti.finiteAdelicUnitaryGroup HeckeRing.GLn IsLocalRing Module
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

namespace TauCeti

variable {n : ℕ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
  {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}

/-- **The cosets `g_U K(𝔑)` decompose `K(𝔑) g_{w,j} K(𝔑)`.** Let `𝔑` be contained in neither `w`
nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, and for each `j`-dimensional
subspace `U` of `k_wⁿ` let `γ_U` be the image of an integral `A` with `A B = ϖ 1` for an integral
`B` and `ker Ā = U`. Then the cosets `c_w^{-j} j_w(γ_Uᵀ) K(𝔑)`, one for each such `U`, are distinct
and their union is `K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`, for `η_j = diag(π 1_j, 1_{n - j})`. -/
theorem isCosetSystem_heckeElement (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    (similitudePrincipalLevel E (Fin n) 𝔑).IsCosetSystem (similitudePrincipalLevel E (Fin n) 𝔑)
      (heckeElement K₀ hw π j (minusculeDiag π n j))
      fun U : {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (Fin n → ResidueField (w.adicCompletionIntegers E)) //
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j} ↦
        heckeElement K₀ hw π j (γ U) := by
  -- the local decomposition of `GL_n(𝒪_w) η_j GL_n(𝒪_w)`, carried to `K(𝔑)` by `j_w`; an element
  -- of `K(𝔑)` in the kernel of the retraction commutes with the image of `j_w`
  have hglob := (isCosetSystem_minusculeDiag_transpose_reps hϖ hπ hj γ hγ).map_of_retraction
    (a := (finiteAdelicUnitaryGroup E (Fin n)).subtype.comp (dualOfSplitPlace E (Fin n) w hw))
    (r := GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)))
    (inverseTranspose_map_proj_dualOfSplitPlace hw)
    (fun _ hh ↦ dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' hh)
    (fun _ hκ ↦ inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel hκ)
    (fun κ hκ ↦ by
      have hc := commute_dualOfSplitPlace_of_mem_ker_inf hw
        (inf_le_inf_left _ (similitudePrincipalLevel_le 𝔑) hκ) (minusculeDiag π n j)
      simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, hc.inv_mul_cancel] using
        (Subgroup.mem_inf.mp hκ).2)
  -- translated by the central `c_w^{-j}`, as `η_jᵀ = η_j`
  simpa only [heckeElement_def, MonoidHom.comp_apply, Subgroup.coe_subtype,
    transposeMulEquiv_minusculeDiag] using hglob.mul_left_of_mem_normalizer
    (c := (centralScalar E K₀ (Fin n) w π ^ j)⁻¹) (Subgroup.mem_normalizer_iff.mpr fun κ ↦ by
      rw [(((commute_centralScalar w π κ).pow_left j).inv_left).eq, mul_inv_cancel_right])

variable (K₀) in
/-- **The summands of `τ_{w,j}` decompose `K(𝔑) g_{w,j} K(𝔑)`.** The coset system of
`TauCeti.isCosetSystem_heckeElement`, indexed as in `TauCeti.tauHecke` by the finite set of
`j`-dimensional subspaces `U` of `k_wⁿ`: the cosets `g_U K(𝔑)` of the summands `[g_U]` of
`τ_{w,j}` are distinct and their union is `K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`. -/
theorem isCosetSystem_heckeElement_tauHecke (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    (similitudePrincipalLevel E (Fin n) 𝔑).IsCosetSystem (similitudePrincipalLevel E (Fin n) 𝔑)
      (heckeElement K₀ hw π j (minusculeDiag π n j))
      fun U : (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (Fin n → ResidueField (w.adicCompletionIntegers E)) |
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset ↦
        heckeElement K₀ hw π j (γ U) :=
  (isCosetSystem_heckeElement hw h𝔑 h𝔑' hϖ hπ hj γ hγ).comp_equiv
    (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _)

/-- **`K(𝔑) g_{w,j} K(𝔑) ⊆ GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, an element `ϖ` of
`𝒪_w` whose image `π` in `E_w` is a unit, and any `j`, the double coset of `c_w^{-j} j_w(η_jᵀ)`
under `K(𝔑)`, for `η_j = diag(π 1_j, 1_{n - j})`, is contained in `GU⁺`. -/
theorem doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (𝔑 : Ideal (𝓞 E))
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (j : ℕ) :
    doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
        (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑) ⊆
      unitarySimilitudesPlus E (Fin n) := fun _ hx ↦
  IsHeckeTriple.mem_of_mem_doubleCoset
    (heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j) hx

variable (K₀) in
/-- **The coset function of `τ_{w,j}` is the indicator of `K(𝔑) g_{w,j} K(𝔑)`.** Let `𝔑` be
contained in neither `w` nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, and for
each `j`-dimensional subspace `U` of `k_wⁿ` let `γ_U` be the image of an integral `A` with
`A B = ϖ 1` for an integral `B` and `ker Ā = U`. The image of `τ_{w,j} = ∑_{dim U = j} [g_U]` in
the functions on `GL_n(𝔸_f) ⧸ K(𝔑)` is the indicator of the image of
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`. -/
theorem coe_mapDomain_coeff_tauHecke (S : Type*) [Semiring S] (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ⇑(Finsupp.mapDomain
        (QuotientGroup.mk : GL (Fin n) 𝔸ᶠ[E] → _ ⧸ similitudePrincipalLevel E (Fin n) 𝔑)
        (tauHecke K₀ hw S π j γ).coeff) =
      ((QuotientGroup.mk : GL (Fin n) 𝔸ᶠ[E] → _ ⧸ similitudePrincipalLevel E (Fin n) 𝔑) ''
        doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
          (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑)).indicator
        1 := by
  rw [← (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ
      hγ).coe_mapDomain_sum_single,
    Finset.sum_coe_sort _ fun U ↦ Finsupp.single (heckeElement K₀ hw π j (γ U)) (1 : S),
    tauHecke_def, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]

end TauCeti

namespace Representation

open TauCeti

variable {S : Type*} [CommSemiring S] {V : Type*} [AddCommMonoid V] [Module S V] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)}

/-- **`τ_{w,j}` acts on `K(𝔑)`-fixed vectors as its double coset operator.** Let `𝔑` be contained
in neither `w` nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, and for each
`j`-dimensional subspace `U` of `k_wⁿ` let `γ_U` be the image of an integral `A` with `A B = ϖ 1`
for an integral `B` and `ker Ā = U`. On a `K(𝔑)`-fixed vector `v` of a
representation `ρ` of `GL_n(𝔸_f)`, `τ_{w,j}` acts as the double coset operator of
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`. -/
theorem asAlgebraHom_tauHecke_apply_eq_doubleCosetOperator
    (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j γ) v =
      ρ.doubleCosetOperator (similitudePrincipalLevel E (Fin n) 𝔑)
        (heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j)) v := by
  rw [doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ hγ) hv,
    finsum_eq_sum_of_fintype, Finset.sum_coe_sort _ fun U ↦ ρ (heckeElement K₀ hw π j (γ U)) v,
    tauHecke_def, map_sum, LinearMap.sum_apply]
  simp only [asAlgebraHom_of]

/-- **`τ_{w,j}` acts on `K(𝔑)`-fixed vectors as its basis element in the Hecke ring.** For an
imaginary quadratic field `K₀ ⊆ E`, let `𝔑` be contained in neither `w` nor `conj w`, `ϖ` a
uniformizer of `𝒪_w` with image `π`, `j ≤ n`, and for each `j`-dimensional subspace `U` of `k_wⁿ`
let `γ_U` be the image of an integral `A` with `A B = ϖ 1` for an integral `B` and `ker Ā = U`. On
a `K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)` over a commutative ring `R`,
`τ_{w,j}` acts as the basis element `[K(𝔑) g_{w,j} K(𝔑)]` of the Hecke ring of the Hecke pair
`(K(𝔑), GU⁺)`, for `g_{w,j} = c_w^{-j} j_w(η_jᵀ)`. -/
theorem asAlgebraHom_tauHecke_apply_eq_invariantsAction {R : Type*} [CommRing R] {V : Type*}
    [AddCommGroup V] [Module R V] [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    (ρ : Representation R (GL (Fin n) 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (v : invariants (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype)) :
    ρ.asAlgebraHom (tauHecke K₀ hw R π j γ) v =
      HeckeCosetModule.invariantsAction (Δ := unitarySimilitudesPlus E (Fin n)) ρ
        (HeckeCosetModule.single R (HeckeCoset.mk _ _
          ⟨heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j),
            heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hπ n j⟩) 1) v := by
  rw [HeckeCosetModule.coe_invariantsAction_single_mk_apply_eq_sum_of_isCosetSystem ρ _
      (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ hγ),
    Finset.sum_coe_sort _ fun U ↦ ρ (heckeElement K₀ hw π j (γ U)) v, tauHecke_def, map_sum,
    LinearMap.sum_apply]
  simp only [asAlgebraHom_of]

end Representation
