/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.Operator
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.Support

/-!
# Hecke operators of `GL_n(E_w)` on the vectors fixed by a principal level of similitudes

Let `E` be a CM field, `𝔸_f` its finite adeles, `G_f = U(1_n)(𝔸_f)` the finite adelic unitary
group, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with rational multipliers and
`K(𝔑) = GU ∩ {g ∈ GL_n(Ô) : g ≡ 1 mod 𝔑Ô}` the principal level of an ideal `𝔑` of `𝓞 E`
(`TauCeti.similitudePrincipalLevel`). Let `w` be a split finite place of `E`, `conj w ≠ w`.

* The homomorphism `j_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`)
  sends `h` to the unitary element with component `(hᵀ)⁻¹` at `w`, the conjugate of `h` at
  `conj w` and `1` elsewhere; it is `ι_w ∘ θ` for the embedding `ι_w`
  (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) and the inverse transpose `θ`.
* If `𝔑` lies in neither `w` nor `conj w`, then `j_w` maps `GL_n(𝒪_w)` into `K(𝔑)`: the integral
  elements of `G_f` that are trivial away from finitely many places not containing `𝔑` lie in
  the principal level of `𝔑`.
* Hence the `K(𝔑)`-fixed vectors of a representation `ρ` of `GL_n(𝔸_f)` are fixed by
  `j_w(GL_n(𝒪_w))`, and on them the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `GL_n(E_w)`,
  `η_j = diag(ϖ_w 1_j, 1_{n - j})`, acting through `j_w`, is the action of the element
  `∑_{dim A = j} [j_w(γ_Aᵀ)]` of the group ring `k[GL_n(𝔸_f)]`, where `γ_A ∈ GL_n(E_w)` is the
  image of an integral matrix with `ϖ_w`-divisible adjoint whose reduction has kernel `A ⊆ k_wⁿ`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace E ι w hw`: the homomorphism `j_w`.

## Main results

* `TauCeti.inf_supportedOn_le_principalUnitaryLevel`: the elements of `K₀` supported on a finite
  set of places not containing `𝔑` lie in the principal level of `𝔑`.
* `TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace_mem_similitudePrincipalLevel`:
  `j_w(GL_n(𝒪_w)) ⊆ K(𝔑)` when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`.
* `TauCeti.finiteAdelicUnitaryGroup.asAlgebraHom_sum_dualOfSplitPlace_apply`: on `K(𝔑)`-fixed
  vectors, `∑_{dim A = j} [j_w(γ_Aᵀ)]` acts as the Hecke operator of `η_j` through `j_w`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from `New.Variety.conjAtSplit`, `New.Variety.SafePlace.mem_levelSpace_conjAtSplit` and
`New.Variety.asAlgebraHom_heckeSum` in `src/Lib/Shimura/HeckeTower/HeckeData.lean` and
`src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean). There the place-by-place
description of the level is proved through valuations of the entries; here it goes through the
subgroup `supportedOn` and the completed ideal.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField HeckeRing.GLn Module IsLocalRing
open scoped NumberField.AdeleRing

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Elements supported away from `𝔑` lie in the principal level.** An element of `K₀` whose
components are `1` away from a finite set `S` of places, none of which contains `𝔑`, lies in the
principal level `K(𝔑)` of `G_f`. -/
theorem inf_supportedOn_le_principalUnitaryLevel {𝔑 : Ideal (𝓞 E)}
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v ∈ S, ¬ 𝔑 ≤ v.asIdeal) :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S ≤ principalUnitaryLevel E ι 𝔑 := by
  rintro g ⟨hK, hS'⟩
  obtain ⟨h, hh⟩ := (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hK)
  refine mem_principalUnitaryLevel_iff.2 ⟨h, hh, fun i j ↦ ?_⟩
  refine mem_completedIdeal_of_forall_notMem_eq_zero hS fun v hv ↦ ?_
  -- the component of `g` at `v ∉ S` is `1`
  have hv1 : ((h i j : 𝔸ᶠ[E]) v) = (1 : Matrix ι ι (v.adicCompletion E)) i j := by
    have h1 := congrArg
      (fun M : GL ι (v.adicCompletion E) ↦ (M : Matrix ι ι (v.adicCompletion E)) i j)
      ((mem_supportedOn_iff.1 hS') v (by simpa using hv))
    simpa [← hh, FiniteAdeleRing.integralGL_apply] using h1
  rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, hv1]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

/-- **The spherical subgroup at a split place lies in the principal level** of every ideal `𝔑`
contained in neither `w` nor `conj w`. -/
theorem sphericalSubgroup_le_principalUnitaryLevel {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) :
    sphericalSubgroup E ι w hw ≤ principalUnitaryLevel E ι 𝔑 := by
  classical
  rw [sphericalSubgroup_eq]
  have h := inf_supportedOn_le_principalUnitaryLevel (ι := ι) (S := {w, w.conjPlace}) (𝔑 := 𝔑)
    fun v hv ↦ by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact h𝔑
      · rwa [Finset.mem_singleton.1 hv]
  rwa [Finset.coe_insert, Finset.coe_singleton] at h

namespace finiteAdelicUnitaryGroup

variable (E ι) in
/-- The homomorphism `j_w : GL_n(E_w) → G_f` at a split place `w` (`conj w ≠ w`): `j_w(h)` has
component `(hᵀ)⁻¹` at `w`, the conjugate of `h` at `conj w` and `1` elsewhere. It is the
embedding `ι_w` (`ofSplitPlace`) composed with the inverse transpose. -/
def dualOfSplitPlace (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) :
    GL ι (w.adicCompletion E) →* finiteAdelicUnitaryGroup E ι :=
  (ofSplitPlace E ι w hw).comp GeneralLinearGroup.inverseTranspose.toMonoidHom

variable {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- `j_w(h) = ι_w((hᵀ)⁻¹)`. -/
theorem dualOfSplitPlace_apply (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw h = ofSplitPlace E ι w hw (GeneralLinearGroup.inverseTranspose h) :=
  (rfl)

/-- `j_w(hᵀ) = ι_w(h⁻¹)`. -/
theorem dualOfSplitPlace_transpose (h : GL ι (w.adicCompletion E)) :
    dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι h).unop =
      ofSplitPlace E ι w hw h⁻¹ := by
  rw [dualOfSplitPlace_apply, GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- The component of `j_w(h)` at `w` is `(hᵀ)⁻¹`. -/
@[simp]
theorem proj_dualOfSplitPlace_self (h : GL ι (w.adicCompletion E)) :
    proj E ι w (dualOfSplitPlace E ι w hw h) = GeneralLinearGroup.inverseTranspose h :=
  proj_ofSplitPlace_self hw _

/-- The component of `j_w(h)` at `conj w` is `σ(h)`, for the isomorphism `σ : E_w ≃ E_{conj w}`
extending the conjugation of `E`. -/
@[simp]
theorem proj_conjPlace_dualOfSplitPlace (h : GL ι (w.adicCompletion E)) :
    proj E ι w.conjPlace (dualOfSplitPlace E ι w hw h) =
      GeneralLinearGroup.map
        (adicCompletionCongr w w.conjPlace (IsCMField.complexConj E).toRingEquiv
          (valuation_conjPlace w) : w.adicCompletion E →+* w.conjPlace.adicCompletion E) h := by
  rw [dualOfSplitPlace_apply, proj_conjPlace_ofSplitPlace]
  -- `σ` commutes with `θ` (`GeneralLinearGroup.map` is `Units.map` of the entrywise map), and
  -- `θ` is an involution
  exact (GeneralLinearGroup.map_inverseTranspose _ _).symm.trans
    (congrArg _ (GeneralLinearGroup.inverseTranspose_inverseTranspose h))

/-- The component of `j_w(h)` at a place other than `w` and `conj w` is `1`. -/
@[simp]
theorem proj_dualOfSplitPlace_of_ne {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u ≠ w.conjPlace) (h : GL ι (w.adicCompletion E)) :
    proj E ι u (dualOfSplitPlace E ι w hw h) = 1 :=
  proj_ofSplitPlace_of_ne hw hu hu' _

/-- **`j_w(GL_n(𝒪_w)) ⊆ K(𝔑)`** for an ideal `𝔑` contained in neither `w` nor `conj w`. -/
theorem dualOfSplitPlace_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {h : GL ι (w.adicCompletion E)}
    (hh : h ∈ integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι) :
    (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) ∈ similitudePrincipalLevel E ι 𝔑 := by
  have hK : dualOfSplitPlace E ι w hw h ∈ principalUnitaryLevel E ι 𝔑 :=
    sphericalSubgroup_le_principalUnitaryLevel hw h𝔑 h𝔑'
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 (inverseTranspose_mem_integralGL_iff.2 hh))
  rwa [principalUnitaryLevel_eq_subgroupOf, Subgroup.mem_subgroupOf] at hK

/-- **The Hecke operators of `GL_n(E_w)` on `K(𝔑)`-fixed vectors, through the group ring.** Let
`𝔑` be contained in neither `w` nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`,
`s` the set of `j`-dimensional subspaces `A` of `k_wⁿ`, and for `A ∈ s` let `γ_A ∈ GL_n(E_w)` be
the image of an integral matrix `M` with `M N = ϖ 1` for an integral `N`, such that the reduction
of `M` has kernel `A`. On a
`K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)`, the element
`∑_{A ∈ s} [j_w(γ_Aᵀ)]` of the group ring acts as the Hecke operator `[K_w η_j K_w]` of
`K_w = GL_n(𝒪_w)` and `η_j = diag(π 1_j, 1_{n - j})` for `ρ ∘ j_w`. -/
theorem asAlgebraHom_sum_dualOfSplitPlace_apply {A V : Type*} [CommSemiring A] [AddCommMonoid V]
    [Module A V] {n : ℕ} (ρ : Representation A (GL (Fin n) 𝔸ᶠ[E]) V) {𝔑 : Ideal (𝓞 E)}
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
    ρ.asAlgebraHom (∑ U ∈ s, MonoidAlgebra.of A _ (dualOfSplitPlace E (Fin n) w hw
        (GeneralLinearGroup.transposeMulEquiv _ (γ U)).unop : GL (Fin n) 𝔸ᶠ[E])) v =
      Representation.doubleCosetOperator
        (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
          (dualOfSplitPlace E (Fin n) w hw)))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
        (minusculeDiag π n j) v := by
  -- `j_w(GL_n(𝒪_w)) ⊆ K(𝔑)` fixes `v`
  have hv' : v ∈ Representation.weightSpace
      ((ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
        (dualOfSplitPlace E (Fin n) w hw))).comp
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).subtype) 1 := by
    rw [Representation.mem_weightSpace]
    intro k
    simpa using Representation.mem_weightSpace.1 hv
      ⟨_, dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' k.property⟩
  rw [doubleCosetOperator_minusculeDiag_apply_eq_sum hϖ hπ hj s hs γ hγ _ hv', map_sum,
    LinearMap.sum_apply]
  simp

end finiteAdelicUnitaryGroup

end TauCeti
