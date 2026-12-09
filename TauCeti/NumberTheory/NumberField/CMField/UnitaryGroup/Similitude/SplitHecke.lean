/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.Operator
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.PrincipalLevel

/-!
# Hecke operators of `GL_n(E_w)` on the vectors fixed by a principal level of similitudes

Let `E` be a CM field, `𝔸_f` its finite adeles, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary
group, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with rational multipliers and
`K(𝔑) = GU ∩ {g ∈ GL_n(Ô) : g ≡ 1 mod 𝔑Ô}` the principal level of an ideal `𝔑` of `𝓞 E`
(`TauCeti.similitudePrincipalLevel`). Let `w` be a split finite place of `E`, `conj w ≠ w`, and
`j_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`) the homomorphism
with component `(hᵀ)⁻¹` at `w`, the conjugate of `h` at `conj w` and `1` elsewhere; it is
`j_w(h) = ι_w((hᵀ)⁻¹)` for the embedding `ι_w` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`)
with component `g` at `w`.

* If `𝔑` lies in neither `w` nor `conj w`, then `j_w` maps `GL_n(𝒪_w)` into `K(𝔑)`, since the
  spherical subgroup at `w` lies in the principal level of `𝔑`
  (`TauCeti.sphericalSubgroup_le_principalUnitaryLevel`).
* Hence the `K(𝔑)`-fixed vectors of a representation `ρ` of `GL_n(𝔸_f)` are fixed by
  `j_w(GL_n(𝒪_w))`, and on them the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `GL_n(E_w)`,
  `η_j = diag(ϖ_w 1_j, 1_{n - j})`, acting through `j_w`, is the action of the element
  `∑_{dim U = j} [j_w(γ_Uᵀ)]` of the group ring `S[GL_n(𝔸_f)]` over a coefficient semiring `S`,
  where `γ_U ∈ GL_n(E_w)` is the image of an integral matrix `A` with `A B = ϖ_w 1` for an
  integral `B`, whose reduction has kernel `U ⊆ k_wⁿ`.
* If `𝔑` is not contained in `conj w`, every `κ ∈ K(𝔑)` is `j_w(h) κ'` with `h ∈ GL_n(𝒪_w)` and
  `κ' ∈ K(𝔑)` trivial at `w`, as `ι_w(κ_w) ∈ K(𝔑)`. An element of `GU` trivial at `w` is a scalar
  at `conj w`, so it commutes with the image of `ι_w`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_mem_similitudePrincipalLevel`:
  `j_w(GL_n(𝒪_w)) ⊆ K(𝔑)` when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`.
* `TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace_map_proj_mem_similitudePrincipalLevel`:
  `ι_w(κ_w) ∈ K(𝔑)` for `κ ∈ K(𝔑)` when `𝔑 ⊄ conj w`.
* `TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_mem_unitarySimilitudes`: an element of
  `GU` trivial at `w` commutes with the image of `ι_w`.
* `TauCeti.finiteAdelicUnitaryGroup.exists_dualOfSplitPlace_mul_eq`: every `κ ∈ K(𝔑)` is `j_w(h) κ'`
  with `h ∈ GL_n(𝒪_w)` and `κ' ∈ K(𝔑)` trivial at `w`, when `𝔑 ⊄ conj w`.
* `Representation.mem_weightSpace_comp_dualOfSplitPlace`: when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`,
  `K(𝔑)`-fixed vectors are fixed by `j_w(GL_n(𝒪_w))`.
* `TauCeti.finiteAdelicUnitaryGroup.asAlgebraHom_sum_dualOfSplitPlace_apply`: when `𝔑 ⊄ w` and
  `𝔑 ⊄ conj w`, on `K(𝔑)`-fixed vectors `∑_{dim U = j} [j_w(γ_Uᵀ)]` acts as the Hecke operator of
  `η_j` through `j_w`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from `New.Variety.SafePlace.mem_levelSpace_conjAtSplit`,
`New.Variety.asAlgebraHom_heckeSum`, `New.Variety.conj_conjAtSplit`,
`New.Variety.commute_conjAtSplit` and `New.Variety.conjAtSplit_dualComponent` in
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField HeckeRing.GLn Module
  IsLocalRing
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

namespace TauCeti.finiteAdelicUnitaryGroup

variable (hw : w.conjPlace ≠ w)

/-- **`j_w(GL_n(𝒪_w)) ⊆ K(𝔑)`** for an ideal `𝔑` contained in neither `w` nor `conj w`. -/
theorem dualOfSplitPlace_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {h : GL ι (w.adicCompletion E)}
    (hh : h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι 𝔑 := by
  have hK : dualOfSplitPlace E ι w hw h ∈ principalUnitaryLevel E ι 𝔑 :=
    sphericalSubgroup_le_principalUnitaryLevel hw h𝔑 h𝔑'
      ((dualOfSplitPlace_mem_sphericalSubgroup_iff hw).2 hh)
  rwa [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf] at hK

/-- **`ι_w(κ_w) ∈ K(𝔑)` for `κ ∈ K(𝔑)`** when `𝔑 ⊄ conj w`: the component of `ι_w(κ_w)` at `w`
is `κ_w`, congruent to `1` modulo `𝔑` as `κ` is, it is integral at `conj w`, where `𝔑` imposes no
congruence, and it is `1` elsewhere. -/
theorem ofSplitPlace_map_proj_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)}
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {κ : GL ι 𝔸ᶠ[E]}
    (hκ : κ ∈ similitudePrincipalLevel E ι 𝔑) :
    (ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ) :
        GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι 𝔑 := by
  obtain ⟨_, -, hN⟩ :=
    FiniteAdeleRing.mem_principalLevel_iff.1 (mem_similitudePrincipalLevel_iff.1 hκ).2
  have hκ₀ : κ ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range := by
    rw [← FiniteAdeleRing.principalLevel_top]
    exact FiniteAdeleRing.principalLevel_mono E ι le_top (mem_similitudePrincipalLevel_iff.1 hκ).2
  have hK : ofSplitPlace E ι w hw
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ) ∈
        principalUnitaryLevel E ι 𝔑 := by
    refine mem_principalUnitaryLevel_iff_forall_valued_le.2
      ⟨(ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2
        (FiniteAdeleRing.mem_range_integralGL_iff_forall_place.1 hκ₀ w), fun u k hk hle i j ↦ ?_⟩
    rcases eq_or_ne u w with rfl | hu
    · have h := FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le.1 (hN i j) u k hk hle
      rw [proj_ofSplitPlace_self, GeneralLinearGroup.map_apply]
      convert h using 2
      simp only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, Matrix.one_apply]
      split <;> simp
    rcases eq_or_ne u w.conjPlace with rfl | hu'
    · exact absurd (hle.trans (Ideal.pow_le_self hk.ne')) h𝔑'
    · simp [proj_ofSplitPlace_of_ne hw hu hu']
  rwa [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf] at hK

/-- **An element of `GU` trivial at `w` commutes with the image of `ι_w`**: its component at
`conj w` is a scalar, since `c g* g = ε 1` and `g*` is trivial at `conj w`. -/
theorem commute_ofSplitPlace_of_mem_unitarySimilitudes {g : GL ι 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E ι)
    (hgw : GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) g = 1)
    (m : GL ι (w.adicCompletion E)) : Commute g (ofSplitPlace E ι w hw m) := by
  set P := (FiniteAdeleRing.proj E w.conjPlace : 𝔸ᶠ[E] →+* w.conjPlace.adicCompletion E)
  obtain ⟨c, hc, ε, h⟩ := mem_unitarySimilitudes_iff.1 hg
  -- `star g` has component `1` at `conj w`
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
  refine FiniteAdeleRing.generalLinearGroup_ext fun v ↦ ?_
  -- as in `FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or`: `generalLinearGroup_ext` reads
  -- components through `(proj E v).toRingHom`, and no rewrite lemma turns it into the
  -- definitionally equal `RingHomClass` coercion used by `hgw` and `proj_eq_map`
  change GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E) (g * _) =
    GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E) (_ * g)
  rw [map_mul, map_mul]
  rcases eq_or_ne v w with rfl | hv
  · rw [hgw, one_mul, mul_one]
  rcases eq_or_ne v w.conjPlace with rfl | hv'
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply, hG, smul_one_mul,
      mul_smul_one]
  · rw [← proj_eq_map, proj_ofSplitPlace_of_ne hw hv hv', one_mul, mul_one]

/-- **Every `κ ∈ K(𝔑)` is `j_w(h) κ'`** with `h ∈ GL_n(𝒪_w)` and `κ' ∈ K(𝔑)` trivial at `w`,
when `𝔑 ⊄ conj w`: take `h = (κ_wᵀ)⁻¹`, so that `j_w(h) = ι_w(κ_w)`. -/
theorem exists_dualOfSplitPlace_mul_eq {𝔑 : Ideal (𝓞 E)} (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal)
    {κ : GL ι 𝔸ᶠ[E]} (hκ : κ ∈ similitudePrincipalLevel E ι 𝔑) :
    ∃ h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι,
      ∃ κ' ∈ similitudePrincipalLevel E ι 𝔑,
        GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ' = 1 ∧
          (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) * κ' = κ := by
  set κw := GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ
  have hh : GeneralLinearGroup.inverseTranspose κw ∈
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
    have hκ₀ : κ ∈ (FiniteAdeleRing.integralGL E ι (R := 𝓞 E)).range := by
      rw [← FiniteAdeleRing.principalLevel_top]
      exact FiniteAdeleRing.principalLevel_mono E ι le_top (mem_similitudePrincipalLevel_iff.1 hκ).2
    rw [inverseTranspose_mem_integralGL_iff]
    exact FiniteAdeleRing.mem_range_integralGL_iff_forall_place.1 hκ₀ w
  have hc : (dualOfSplitPlace E ι w hw (GeneralLinearGroup.inverseTranspose κw) : GL ι 𝔸ᶠ[E]) ∈
      similitudePrincipalLevel E ι 𝔑 := by
    rw [dualOfSplitPlace_apply, GeneralLinearGroup.inverseTranspose_inverseTranspose]
    exact ofSplitPlace_map_proj_mem_similitudePrincipalLevel hw h𝔑' hκ
  refine ⟨_, hh, _, mul_mem (inv_mem hc) hκ, ?_, mul_inv_cancel_left _ _⟩
  rw [map_mul, map_inv, ← proj_eq_map, proj_dualOfSplitPlace_self,
    GeneralLinearGroup.inverseTranspose_inverseTranspose, inv_mul_cancel]

end TauCeti.finiteAdelicUnitaryGroup

namespace Representation

open TauCeti TauCeti.finiteAdelicUnitaryGroup

/-- **`K(𝔑)`-fixed vectors are fixed by `j_w(GL_n(𝒪_w))`** when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`: in a
representation `ρ` of `GL_n(𝔸_f)`, a vector fixed by `K(𝔑)` is fixed by `GL_n(𝒪_w)` acting through
`j_w`. -/
theorem mem_weightSpace_comp_dualOfSplitPlace {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] (ρ : Representation S (GL ι 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E ι 𝔑).subtype) 1) :
    v ∈ weightSpace
      ((ρ.comp ((finiteAdelicUnitaryGroup E ι).subtype.comp (dualOfSplitPlace E ι w hw))).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι).subtype) 1 := by
  rw [mem_weightSpace]
  intro k
  simpa using mem_weightSpace.1 hv
    ⟨_, dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' k.property⟩

end Representation

namespace TauCeti.finiteAdelicUnitaryGroup

variable (hw : w.conjPlace ≠ w)

/-- **The Hecke operators of `GL_n(E_w)` on `K(𝔑)`-fixed vectors, through the group ring.** Let
`𝔑` be contained in neither `w` nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`,
`s` the set of `j`-dimensional subspaces `U` of `k_wⁿ`, and for `U ∈ s` let `γ_U ∈ GL_n(E_w)` be
the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`, such that the reduction
of `A` has kernel `U`. On a `K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)` over a
coefficient semiring `S`, the element `∑_{U ∈ s} [j_w(γ_Uᵀ)]` of the group ring acts as the Hecke
operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `η_j = diag(π 1_j, 1_{n - j})` for `ρ ∘ j_w`. -/
theorem asAlgebraHom_sum_dualOfSplitPlace_apply {S V : Type*} [CommSemiring S] [AddCommMonoid V]
    [Module S V] {n : ℕ} (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) {𝔑 : Ideal (𝓞 E)}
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
    ρ.asAlgebraHom (∑ U ∈ s, MonoidAlgebra.of S _ (dualOfSplitPlace E (Fin n) w hw
        (GeneralLinearGroup.transposeMulEquiv _ (γ U)).unop : GL (Fin n) 𝔸ᶠ[E])) v =
      Representation.doubleCosetOperator
        (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
          (dualOfSplitPlace E (Fin n) w hw)))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j) v := by
  rw [doubleCosetOperator_minusculeDiag_apply_eq_sum hϖ hπ hj s hs γ hγ _
    (ρ.mem_weightSpace_comp_dualOfSplitPlace hw h𝔑 h𝔑' hv), map_sum, LinearMap.sum_apply]
  simp

end TauCeti.finiteAdelicUnitaryGroup
