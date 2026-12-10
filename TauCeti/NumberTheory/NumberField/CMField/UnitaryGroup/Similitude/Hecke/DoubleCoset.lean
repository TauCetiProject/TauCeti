/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.Tau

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
  `g_{w,j} = c_w^{-j} j_w(η_jᵀ)`, `η_j = diag(π 1_j, 1_{n - j})`, which is contained in `GU⁺`.
  For `GL_n(𝒪_w)` the cosets `γ_Uᵀ GL_n(𝒪_w)` decompose `GL_n(𝒪_w) η_j GL_n(𝒪_w)`
  (`HeckeRing.GLn.isCosetSystem_transpose_minusculeDiag`); `κ ↦ (κ_wᵀ)⁻¹` retracts `j_w`, maps
  `K(𝔑)` into `GL_n(𝒪_w)`, and the elements of `K(𝔑)` in its kernel commute with the image of
  `j_w`, so `j_w` carries this decomposition to one of `K(𝔑) j_w(η_jᵀ) K(𝔑)`
  (`Subgroup.IsCosetSystem.map_of_retraction`), and the central `c_w^{-j}` translates it.
* Hence the coset function `x K(𝔑) ↦ ∑_{g_U K(𝔑) = x K(𝔑)} 1` of
  `τ_{w,j} = ∑_{dim U = j} [g_U]` (`TauCeti.tauHecke`), evaluated on the ambient quotient
  `GL_n(𝔸_f) ⧸ K(𝔑)`, is the indicator of `K(𝔑) g_{w,j} K(𝔑)`: the function corresponding to the
  basis element of this double coset in the Hecke ring of the Hecke pair `(K(𝔑), GU⁺)`. On
  `K(𝔑)`-fixed vectors of a representation of `GL_n(𝔸_f)`, `τ_{w,j}` acts as the double coset
  operator of `K(𝔑) g_{w,j} K(𝔑)`.

The decomposition is for `GL_n` indexed by `Fin n`, as is `η_j` (`HeckeRing.GLn.minusculeDiag`).

## Main results

* `TauCeti.isCosetSystem_heckeElement`: the cosets `g_U K(𝔑)` are distinct and fill
  `K(𝔑) g_{w,j} K(𝔑)`; `TauCeti.isCosetSystem_heckeElement_tauHecke`: the same, indexed as the
  summands of `τ_{w,j}`.
* `TauCeti.heckeElement_minusculeDiag_mem_unitarySimilitudesPlus`,
  `TauCeti.doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus`:
  `K(𝔑) g_{w,j} K(𝔑) ⊆ GU⁺`.
* `TauCeti.mapDomain_coeff_tauHecke_apply`: the coset function of `τ_{w,j}` is the indicator of
  `K(𝔑) g_{w,j} K(𝔑)`.
* `Representation.asAlgebraHom_tauHecke_apply_eq_doubleCosetOperator`: on `K(𝔑)`-fixed vectors
  `τ_{w,j}` acts as the double coset operator of `K(𝔑) g_{w,j} K(𝔑)`.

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
nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, `s` the set of `j`-dimensional
subspaces `U` of `k_wⁿ`, and for `U ∈ s` let `γ_U` be the image of an integral `A` with `A B = ϖ 1`
for an integral `B` and `ker Ā = U`. Then the cosets
`c_w^{-j} j_w(γ_Uᵀ) K(𝔑)`, `U ∈ s`, are distinct and their union is
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`, for `η_j = diag(π 1_j, 1_{n - j})`. -/
theorem isCosetSystem_heckeElement (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    (similitudePrincipalLevel E (Fin n) 𝔑).IsCosetSystem (similitudePrincipalLevel E (Fin n) 𝔑)
      (heckeElement K₀ hw π j (minusculeDiag π n j))
      fun U : s ↦ heckeElement K₀ hw π j (γ U) := by
  -- the local decomposition of `GL_n(𝒪_w) η_jᵀ GL_n(𝒪_w) = GL_n(𝒪_w) η_j GL_n(𝒪_w)`
  have hloc := (Subgroup.isCosetSystem_congr_of_mem
    ((transpose_mem_doubleCoset_minusculeDiag_iff π j _).2 (mem_doubleCoset_self _ _ _))).2
    (isCosetSystem_transpose_minusculeDiag hϖ hπ hj s hs γ hγ)
  -- carried to `K(𝔑)` by `j_w`, then translated by the central `c_w^{-j}`
  have hglob := hloc.map_of_retraction
    (a := (finiteAdelicUnitaryGroup E (Fin n)).subtype.comp (dualOfSplitPlace E (Fin n) w hw))
    (r := GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)))
    (inverseTranspose_map_proj_dualOfSplitPlace hw)
    (fun _ hh ↦ dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' hh)
    (fun _ hκ ↦ inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel hκ)
    (fun _ hκ ↦ commute_dualOfSplitPlace_of_mem_ker_inf hw hκ _)
  simpa only [heckeElement_def, MonoidHom.comp_apply, Subgroup.coe_subtype] using
    hglob.mul_left_of_commute
    (c := (centralScalar E K₀ (Fin n) w π ^ j)⁻¹)
    fun κ _ ↦ ((commute_centralScalar w π κ).pow_left j).inv_left

variable (K₀) in
/-- **The summands of `τ_{w,j}` decompose `K(𝔑) g_{w,j} K(𝔑)`.** The coset system of
`TauCeti.isCosetSystem_heckeElement`, indexed as in `TauCeti.tauHecke` by the finite set of
`j`-dimensional subspaces `U` of `k_wⁿ`, for representatives `γ_U` given for every such `U`: the
cosets `g_U K(𝔑)` of the summands `[g_U]` of `τ_{w,j}` are distinct and their union is
`K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)`. -/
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
  isCosetSystem_heckeElement hw h𝔑 h𝔑' hϖ hπ hj _ (fun _ ↦ Set.Finite.mem_toFinset _) γ
    fun U hU ↦ hγ U ((Set.Finite.mem_toFinset _).1 hU)

/-- **`g_{w,j}` lies in `GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, a uniformizer `ϖ` of
`𝒪_w` with image `π` and `j ≤ n`, the element `c_w^{-j} j_w(η_jᵀ)`, for
`η_j = diag(π 1_j, 1_{n - j})`, lies in `GU⁺`. -/
theorem heckeElement_minusculeDiag_mem_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n) :
    heckeElement K₀ hw π j (minusculeDiag π n j) ∈ unitarySimilitudesPlus E (Fin n) := by
  have hAB := minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j
  have h := heckeElement_mem_unitarySimilitudesPlus (K₀ := K₀) hw hπ hAB
    (map_minusculeDiagLift hπ n j)
  rwa [finrank_residueKer_eq_of_associated_det hϖ hAB (j := j)
    (.of_eq (det_minusculeDiagLift ϖ hj))] at h

/-- **`K(𝔑) g_{w,j} K(𝔑) ⊆ GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, a uniformizer `ϖ`
of `𝒪_w` with image `π` and `j ≤ n`, the double coset of `c_w^{-j} j_w(η_jᵀ)` under `K(𝔑)`, for
`η_j = diag(π 1_j, 1_{n - j})`, is contained in `GU⁺`. -/
theorem doubleCoset_heckeElement_minusculeDiag_subset_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] (𝔑 : Ideal (𝓞 E)) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n) :
    doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
        (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑) ⊆
      unitarySimilitudesPlus E (Fin n) := fun _ hx ↦
  IsHeckeTriple.mem_of_mem_doubleCoset
    (heckeElement_minusculeDiag_mem_unitarySimilitudesPlus hw hϖ hπ hj) hx

variable (K₀) in
/-- **The coset function of `τ_{w,j}` is the indicator of `K(𝔑) g_{w,j} K(𝔑)`.** Let `𝔑` be
contained in neither `w` nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, and for
each `j`-dimensional subspace `U` of `k_wⁿ` let `γ_U` be the image of an integral `A` with
`A B = ϖ 1` for an integral `B` and `ker Ā = U`. The image of
`τ_{w,j} = ∑_{dim U = j} [g_U]` in the functions on `GL_n(𝔸_f) ⧸ K(𝔑)` takes the value `1` at the
cosets in `K(𝔑) c_w^{-j} j_w(η_jᵀ) K(𝔑)` and `0` elsewhere. -/
theorem mapDomain_coeff_tauHecke_apply (S : Type*) [Semiring S] (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (x : GL (Fin n) 𝔸ᶠ[E]) :
    Finsupp.mapDomain
        (QuotientGroup.mk : GL (Fin n) 𝔸ᶠ[E] → _ ⧸ similitudePrincipalLevel E (Fin n) 𝔑)
        (tauHecke K₀ hw S π j γ).coeff x =
      (doubleCoset (heckeElement K₀ hw π j (minusculeDiag π n j))
        (similitudePrincipalLevel E (Fin n) 𝔑) (similitudePrincipalLevel E (Fin n) 𝔑)).indicator
          1 x := by
  rw [← (isCosetSystem_heckeElement_tauHecke K₀ hw h𝔑 h𝔑' hϖ hπ hj γ
      hγ).mapDomain_sum_single_apply,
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

end Representation
