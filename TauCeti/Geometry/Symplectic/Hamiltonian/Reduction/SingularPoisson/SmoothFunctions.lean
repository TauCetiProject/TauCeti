/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.OrbitPreimage
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson
public import TauCeti.RingTheory.Poisson.Basic

/-!
# The Poisson algebra of smooth functions on a singular reduced space

Let a Lie group `G` act smoothly on a symplectic manifold `(M, σ)` by symplectomorphisms, with
coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `O` be the coadjoint orbit of a value
`c ∈ 𝔤*`. The singular reduced space `X = μ⁻¹(O) / G` is in general not a manifold. Following
Arms, Cushman and Gotay, and Sjamaar and Lerman, its smooth functions are the functions `F` on `X`
whose pullback to `μ⁻¹(O)` is the restriction of a smooth `G`-invariant function `f` on `M`,
`F [x] = f x`. This file shows that they form a Poisson algebra of continuous functions on `X`:

* **The algebra.** These functions form a subalgebra `C^∞(X)` of the algebra of real functions on
  `X` (`reducedSmoothFunctions`), and each of them is continuous for the quotient topology
  (`continuous_of_mem_reducedSmoothFunctions`).
* **The bracket.** For `F₁, F₂ ∈ C^∞(X)`, the reduced Poisson bracket `{F₁, F₂}` evaluates the
  bracket `{f₁, f₂}` of chosen smooth invariant lifts at a chosen representative of each orbit
  (`reducedPoissonBracket`), and it is `0` when `F₁` or `F₂` is not smooth
  (`reducedPoissonBracket_of_notMem`). When `M` is boundaryless and `G` preserves the
  nondegenerate form `σ`, these choices do not matter: `{F₁, F₂} [x] = {f₁, f₂} x` for all smooth
  invariant lifts `f₁`, `f₂` and every `x ∈ μ⁻¹(O)` (`reducedPoissonBracket_mk`). Indeed two lifts
  of `F` differ by an invariant function vanishing on `μ⁻¹(O)`, whose bracket with an invariant
  function vanishes on `μ⁻¹(O)` by Noether's theorem
  (`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero`), and
  the bracket of invariant functions is invariant
  (`TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`). The bracket of two smooth functions is
  smooth (`reducedPoissonBracket_mem`), and its value at an orbit depends only on the germs of the
  two functions there (`reducedPoissonBracket_apply_eq_of_eventuallyEq`).
* **The Poisson algebra.** The reduced bracket is bilinear, alternating
  (`reducedPoissonBracket_self`) and antisymmetric (`neg_reducedPoissonBracket`), a derivation of
  the product in each argument (the Leibniz rule, `reducedPoissonBracket_mul_left` and
  `reducedPoissonBracket_mul_right`), and satisfies the Jacobi identity
  (`reducedPoissonBracket_jacobi`). Thanks to the value `0` off `C^∞(X)`, each law
  assumes only the smoothness it needs; the alternating law, antisymmetry, homogeneity and the
  Jacobi identity assume none. The alternating law and antisymmetry assume nothing on `σ` or `M`
  either, since both sides use the same chosen lifts. For a symplectic `σ` preserved by `G`, the
  reduced bracket is thus a Poisson bracket on the algebra `C^∞(X)`
  (`reducedSmoothFunctionsPoissonBracket`).
* **The quotient description.** Passing to reduced functions identifies `C^∞(X)` with the quotient
  `C^∞(M)^G / I_Z` of the invariant Poisson Lie subalgebra by the vanishing ideal of
  `Z = μ⁻¹(O)` (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`), and the reduced bracket
  is the bracket of that Lie algebra (`levelVanishingLieIdealQuotientEquiv`,
  `levelVanishingLieIdealQuotientEquiv_lie`).

No properness of the action and no regularity of `c` is needed. The Poisson algebras of germs of
smooth functions are in
`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.Germ`. For a proper action, the
restriction of `C^∞(X)` to the orbit-type strata of `X` is in
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.SmoothFunctions`.

## Main definitions

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `reducedSmoothFunctions`: the algebra `C^∞(X)` of smooth functions on `X = μ⁻¹(O) / G`.
* `reducedPoissonBracket`: the Poisson bracket of two smooth functions on `X`.
* `reducedSmoothFunctionsPoissonBracket`: the reduced bracket as a Poisson bracket on the algebra
  `C^∞(X)`.
* `levelVanishingLieIdealQuotientEquiv`: the identification of `C^∞(M)^G / I_Z` with `C^∞(X)`.

## Main results

* `continuous_of_mem_reducedSmoothFunctions`: smooth functions on `X` are continuous.
* `reducedPoissonBracket_mk`: the reduced bracket is computed by any invariant smooth lifts.
* `reducedPoissonBracket_apply_eq_of_eventuallyEq`: the reduced bracket is local.
* `reducedPoissonBracket_of_notMem`: off `C^∞(X)` the reduced bracket is `0`.
* `reducedPoissonBracket_mem`: the reduced bracket takes values in `C^∞(X)`.
* `reducedPoissonBracket_add_left`, `reducedPoissonBracket_add_right`,
  `reducedPoissonBracket_smul_left`, `reducedPoissonBracket_smul_right`,
  `neg_reducedPoissonBracket`, `reducedPoissonBracket_mul_left`,
  `reducedPoissonBracket_mul_right`, `reducedPoissonBracket_jacobi`: `C^∞(X)` is a Poisson algebra.
* `reducedPoissonBracket_self`: the reduced bracket is alternating, `{F, F} = 0`.
* `reducedPoissonBracket_const_left`, `reducedPoissonBracket_const_right`: constants are central
  for the reduced bracket, with the case `0` as `reducedPoissonBracket_zero_left` and
  `reducedPoissonBracket_zero_right`.
* `levelVanishingLieIdealQuotientEquiv_lie`: the identification with `C^∞(M)^G / I_Z` carries
  the Lie bracket of the quotient to the reduced bracket.

## References

* J. M. Arms, R. H. Cushman, M. J. Gotay, *A universal reduction procedure for Hamiltonian group
  actions*, in *The Geometry of Hamiltonian Systems* (T. Ratiu, ed.), MSRI Publications 22,
  Springer, 1991, 33–51.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Example 1.11 (the smooth functions `C^∞(M)^G / I` on the reduced space, after
  Arms, Cushman and Gotay), Definition 1.12 (stratified symplectic spaces) and Proposition 3.1
  (the bracket of two smooth functions on the reduced space is smooth).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 (the reduced space at a locally closed coadjoint orbit).
-/

public section

noncomputable section

open Filter Function MulAction Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm.IsEquivariantMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} {c : Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ)

/-! ### Smooth functions on the reduced space -/

variable (c) in
/-- **The smooth functions on the singular reduced space** `X = μ⁻¹(O) / G`, for the coadjoint
orbit `O` of `c`: the functions `F` on `X` with `F [x] = f x` on `μ⁻¹(O)` for a smooth `G`-invariant
function `f` on `M`. They form a subalgebra of the algebra of real functions on `X`. -/
def reducedSmoothFunctions :
    Subalgebra ℝ (orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) where
  carrier := {F | ∃ f : M → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f ∧ (∀ (a : G) x, f (a • x) = f x) ∧
    ∀ x : h.orbitPreimageSubMulAction c, F (Quotient.mk _ x) = f x}
  mul_mem' := by
    rintro _ _ ⟨f, hf, hfG, hF⟩ ⟨g, hg, hgG, hG⟩
    exact ⟨f * g, hf.mul hg, fun a x ↦ by simp [hfG, hgG], fun x ↦ by simp [hF, hG]⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, hfG, hF⟩ ⟨g, hg, hgG, hG⟩
    exact ⟨f + g, hf.add hg, fun a x ↦ by simp [hfG, hgG], fun x ↦ by simp [hF, hG]⟩
  algebraMap_mem' r := ⟨fun _ ↦ r, contMDiff_const, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- A function on the reduced space is smooth exactly when it is induced by a smooth invariant
function on `M`. -/
theorem mem_reducedSmoothFunctions_iff
    {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} :
    F ∈ h.reducedSmoothFunctions c ↔ ∃ f : M → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f ∧
      (∀ (a : G) x, f (a • x) = f x) ∧
        ∀ x : h.orbitPreimageSubMulAction c, F (Quotient.mk _ x) = f x :=
  Iff.rfl

/-- **Smooth functions on the reduced space are continuous** for the quotient topology. -/
theorem continuous_of_mem_reducedSmoothFunctions
    {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF : F ∈ h.reducedSmoothFunctions c) : Continuous F := by
  obtain ⟨f, hf, -, hF⟩ := hF
  rw [isQuotientMap_quotient_mk'.continuous_iff]
  exact (hf.continuous.comp continuous_subtypeVal).congr fun x ↦ (hF x).symm

/-! ### The reduced Poisson bracket -/

variable (c) in
/-- **The Poisson bracket on the singular reduced space.** For smooth functions `F₁`, `F₂` on
`X = μ⁻¹(O) / G`, it is `q ↦ {f₁, f₂} x_q`, for chosen smooth invariant lifts `f₁`, `f₂` of `F₁`,
`F₂` to `M` and the chosen representative `x_q = q.out ∈ μ⁻¹(O)` of each orbit `q`. It is `0` when
`F₁` or `F₂` is not smooth (`reducedPoissonBracket_of_notMem`). When `M` is boundaryless and `G`
preserves the nondegenerate form `σ`, it does not depend on these choices: it is
`[x] ↦ {f₁, f₂} x` for all smooth invariant lifts `f₁`, `f₂` and every `x ∈ μ⁻¹(O)`
(`reducedPoissonBracket_mk`). -/
def reducedPoissonBracket (F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) :
    orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ :=
  open Classical in
  if hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c then
    fun q ↦ σ.poissonBracket hF.1.choose hF.2.choose (q.out : M)
  else 0

/-- The reduced bracket is `0` unless both functions are smooth on the reduced space. -/
theorem reducedPoissonBracket_of_notMem
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF : ¬(F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c)) :
    h.reducedPoissonBracket c F₁ F₂ = 0 := by
  rw [reducedPoissonBracket, dite_eq_right hF]

/-- The reduced bracket is `0` when its first argument is not smooth on the reduced space. -/
theorem reducedPoissonBracket_of_notMem_left
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∉ h.reducedSmoothFunctions c) : h.reducedPoissonBracket c F₁ F₂ = 0 :=
  h.reducedPoissonBracket_of_notMem fun hF ↦ hF₁ hF.1

/-- The reduced bracket is `0` when its second argument is not smooth on the reduced space. -/
theorem reducedPoissonBracket_of_notMem_right
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₂ : F₂ ∉ h.reducedSmoothFunctions c) : h.reducedPoissonBracket c F₁ F₂ = 0 :=
  h.reducedPoissonBracket_of_notMem fun hF ↦ hF₂ hF.2

/-- **The reduced bracket is alternating**, `{F, F} = 0`. For smooth `F` both chosen lifts are the
same function, whose bracket with itself vanishes. -/
@[simp]
theorem reducedPoissonBracket_self (F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) :
    h.reducedPoissonBracket c F F = 0 := by
  by_cases hF : F ∈ h.reducedSmoothFunctions c
  · ext q
    rw [reducedPoissonBracket, dite_eq_left ⟨hF, hF⟩, Pi.zero_apply]
    exact poissonBracket_self σ _ (q.out : M)
  · exact h.reducedPoissonBracket_of_notMem_left hF

/-- **The reduced bracket is antisymmetric**, `-{F₂, F₁} = {F₁, F₂}`. Both brackets use the same
chosen lifts, so this holds for every two-form `σ`. -/
theorem neg_reducedPoissonBracket
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} :
    -h.reducedPoissonBracket c F₂ F₁ = h.reducedPoissonBracket c F₁ F₂ := by
  by_cases hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c
  · ext q
    rw [Pi.neg_apply, reducedPoissonBracket, reducedPoissonBracket, dite_eq_left hF,
      dite_eq_left hF.symm]
    exact neg_poissonBracket σ _ _ (q.out : M)
  · rw [h.reducedPoissonBracket_of_notMem hF, h.reducedPoissonBracket_of_notMem (hF ∘ And.symm),
      neg_zero]

variable [BoundarylessManifold I' M]

/-- Two smooth functions agreeing at the points of `μ⁻¹(O)` near `x ∈ μ⁻¹(O)` have the same
Poisson bracket at `x` with a smooth invariant function. -/
private theorem poissonBracket_eq_of_eventuallyEq (hσ : σ.IsNondegenerate) {f f' g : M → ℝ}
    (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (hf' : ContMDiff I' 𝓘(ℝ) ∞ f') (hg : ContMDiff I' 𝓘(ℝ) ∞ g)
    (hgG : ∀ (a : G) x, g (a • x) = g x) (x : h.orbitPreimageSubMulAction c)
    (hff' : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, f y = f' y) :
    σ.poissonBracket g f x = σ.poissonBracket g f' x := by
  have h0 := h.toIsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eventuallyEq_zero hσ
    (hg.of_le (by simp)) hgG (g := f - f')
    (S := range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))
    ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction x).1 x.property) (by
      rw [← h.coe_orbitPreimageSubMulAction]
      exact (eventually_nhds_subtype_iff _ x fun y ↦ (f - f') y = 0).1
        (hff'.mono fun y hy ↦ sub_eq_zero.2 hy))
  rwa [poissonBracket_sub_right (hf.mdifferentiableAt (by simp))
    (hf'.mdifferentiableAt (by simp)), sub_eq_zero] at h0

/-- The Poisson bracket of smooth functions at `x ∈ μ⁻¹(O)` depends only on their values at the
points of `μ⁻¹(O)` near `x`: if `f₁ = f₁'` and `f₂ = f₂'` there, and `f₁` and `f₂'` are invariant,
then `{f₁, f₂} x = {f₁', f₂'} x`. -/
private theorem poissonBracket_congr_of_eventuallyEq (hσ : σ.IsNondegenerate)
    {f₁ f₁' f₂ f₂' : M → ℝ} (hf₁ : ContMDiff I' 𝓘(ℝ) ∞ f₁) (hf₁' : ContMDiff I' 𝓘(ℝ) ∞ f₁')
    (hf₂ : ContMDiff I' 𝓘(ℝ) ∞ f₂) (hf₂' : ContMDiff I' 𝓘(ℝ) ∞ f₂')
    (hf₁G : ∀ (a : G) x, f₁ (a • x) = f₁ x) (hf₂'G : ∀ (a : G) x, f₂' (a • x) = f₂' x)
    (x : h.orbitPreimageSubMulAction c)
    (h₁ : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, f₁ y = f₁' y)
    (h₂ : ∀ᶠ y : h.orbitPreimageSubMulAction c in 𝓝 x, f₂ y = f₂' y) :
    σ.poissonBracket f₁ f₂ x = σ.poissonBracket f₁' f₂' x := by
  rw [h.poissonBracket_eq_of_eventuallyEq hσ hf₂ hf₂' hf₁ hf₁G x h₂, ← neg_poissonBracket,
    h.poissonBracket_eq_of_eventuallyEq hσ hf₁ hf₁' hf₂' hf₂'G x h₁, neg_poissonBracket]

/-- At an orbit `q`, the reduced bracket is the bracket of any smooth invariant lifts at the chosen
representative of `q`. -/
private theorem reducedPoissonBracket_eq_poissonBracket_out (hσ : σ.IsNondegenerate)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff I' 𝓘(ℝ) ∞ f₁) (hf₁G : ∀ (a : G) x, f₁ (a • x) = f₁ x)
    (hF₁ : ∀ x : h.orbitPreimageSubMulAction c, F₁ (Quotient.mk _ x) = f₁ x)
    (hf₂ : ContMDiff I' 𝓘(ℝ) ∞ f₂) (hf₂G : ∀ (a : G) x, f₂ (a • x) = f₂ x)
    (hF₂ : ∀ x : h.orbitPreimageSubMulAction c, F₂ (Quotient.mk _ x) = f₂ x)
    (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) :
    h.reducedPoissonBracket c F₁ F₂ q = σ.poissonBracket f₁ f₂ (q.out : M) := by
  have hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c :=
    ⟨⟨f₁, hf₁, hf₁G, hF₁⟩, ⟨f₂, hf₂, hf₂G, hF₂⟩⟩
  obtain ⟨hg₁, hg₁G, hG₁⟩ := hF.1.choose_spec
  obtain ⟨hg₂, -, hG₂⟩ := hF.2.choose_spec
  -- The chosen lifts agree with `f₁` and `f₂` on `μ⁻¹(O)`.
  rw [reducedPoissonBracket, dite_eq_left hF]
  exact h.poissonBracket_congr_of_eventuallyEq hσ hg₁ hf₁ hg₂ hf₂ hg₁G hf₂G q.out
    (.of_forall fun y ↦ (hG₁ y).symm.trans (hF₁ y)) (.of_forall fun y ↦ (hG₂ y).symm.trans (hF₂ y))

/-- **The reduced bracket is local**: its value at an orbit `q` depends only on the germs at `q` of
the two smooth functions. -/
theorem reducedPoissonBracket_apply_eq_of_eventuallyEq (hσ : σ.IsNondegenerate)
    {F₁ F₁' F₂ F₂' : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₁' : F₁' ∈ h.reducedSmoothFunctions c)
    (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) (hF₂' : F₂' ∈ h.reducedSmoothFunctions c)
    {q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)}
    (h₁ : F₁ =ᶠ[𝓝 q] F₁') (h₂ : F₂ =ᶠ[𝓝 q] F₂') :
    h.reducedPoissonBracket c F₁ F₂ q = h.reducedPoissonBracket c F₁' F₂' q := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₁', hf₁', hf₁'G, hF₁'⟩ := hF₁'
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  obtain ⟨f₂', hf₂', hf₂'G, hF₂'⟩ := hF₂'
  -- Lifts of functions agreeing near `q` agree on `μ⁻¹(O)` near the representative of `q`.
  have hmk : Tendsto (Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c))) (𝓝 q.out)
      (𝓝 (Quotient.mk _ q.out)) := continuous_quotient_mk'.tendsto q.out
  rw [Quotient.out_eq] at hmk
  rw [h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂,
    h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁' hf₁'G hF₁' hf₂' hf₂'G hF₂']
  exact h.poissonBracket_congr_of_eventuallyEq hσ hf₁ hf₁' hf₂ hf₂' hf₁G hf₂'G q.out
    ((hmk.eventually h₁).mono fun y hy ↦ (hF₁ y).symm.trans (hy.trans (hF₁' y)))
    ((hmk.eventually h₂).mono fun y hy ↦ (hF₂ y).symm.trans (hy.trans (hF₂' y)))

/-- **The reduced bracket is computed by any lifts.** Let `M` be boundaryless and let `G` preserve
the nondegenerate form `σ`. If `f₁` and `f₂` are smooth invariant lifts of `F₁` and `F₂` to `M`,
then `{F₁, F₂} [x] = {f₁, f₂} x` for every `x ∈ μ⁻¹(O)`. -/
theorem reducedPoissonBracket_mk (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff I' 𝓘(ℝ) ∞ f₁) (hf₁G : ∀ (a : G) x, f₁ (a • x) = f₁ x)
    (hF₁ : ∀ x : h.orbitPreimageSubMulAction c, F₁ (Quotient.mk _ x) = f₁ x)
    (hf₂ : ContMDiff I' 𝓘(ℝ) ∞ f₂) (hf₂G : ∀ (a : G) x, f₂ (a • x) = f₂ x)
    (hF₂ : ∀ x : h.orbitPreimageSubMulAction c, F₂ (Quotient.mk _ x) = f₂ x)
    (x : h.orbitPreimageSubMulAction c) :
    h.reducedPoissonBracket c F₁ F₂ (Quotient.mk _ x) = σ.poissonBracket f₁ f₂ x := by
  -- The representative of the orbit of `x` is a translate `a • x`.
  obtain ⟨a, ha⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact
    (Quotient.out_eq (Quotient.mk (orbitRel G (h.orbitPreimageSubMulAction c)) x))))
  rw [h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂, ← ha,
    SubMulAction.val_smul, poissonBracket_smul_invariant (I := I) hσG hf₁G hf₂G]

/-- The bracket `{f₁, f₂}` of smooth invariant lifts of `F₁` and `F₂` is a smooth invariant lift of
`{F₁, F₂}`. -/
private theorem poissonBracket_isLift (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f₁ f₂ : M → ℝ}
    (hf₁ : ContMDiff I' 𝓘(ℝ) ∞ f₁) (hf₁G : ∀ (a : G) x, f₁ (a • x) = f₁ x)
    (hF₁ : ∀ x : h.orbitPreimageSubMulAction c, F₁ (Quotient.mk _ x) = f₁ x)
    (hf₂ : ContMDiff I' 𝓘(ℝ) ∞ f₂) (hf₂G : ∀ (a : G) x, f₂ (a • x) = f₂ x)
    (hF₂ : ∀ x : h.orbitPreimageSubMulAction c, F₂ (Quotient.mk _ x) = f₂ x) :
    ContMDiff I' 𝓘(ℝ) ∞ (σ.poissonBracket f₁ f₂) ∧
      (∀ (a : G) x, σ.poissonBracket f₁ f₂ (a • x) = σ.poissonBracket f₁ f₂ x) ∧
        ∀ x : h.orbitPreimageSubMulAction c,
          h.reducedPoissonBracket c F₁ F₂ (Quotient.mk _ x) = σ.poissonBracket f₁ f₂ x :=
  ⟨hσ.contMDiff_poissonBracket le_rfl (by simpa using hf₁) (by simpa using hf₂),
    poissonBracket_smul_invariant (I := I) hσG hf₁G hf₂G,
    h.reducedPoissonBracket_mk hσ hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂⟩

/-- **The bracket of two functions on the reduced space is smooth**: for smooth `F₁`, `F₂` it has
the bracket of their lifts as a lift, and otherwise it is `0`. -/
theorem reducedPoissonBracket_mem (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) :
    h.reducedPoissonBracket c F₁ F₂ ∈ h.reducedSmoothFunctions c := by
  by_cases hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c
  · obtain ⟨⟨f₁, hf₁, hf₁G, hF₁⟩, ⟨f₂, hf₂, hf₂G, hF₂⟩⟩ := hF
    exact ⟨_, h.poissonBracket_isLift hσ hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂⟩
  · rw [h.reducedPoissonBracket_of_notMem hF]
    exact zero_mem _

/-! ### The Poisson algebra -/

section PoissonAlgebra

variable {F F₁ F₂ F₃ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}

/-- **Constants are central for the reduced bracket**: the bracket with a constant function on the
right is `0`. -/
@[simp]
theorem reducedPoissonBracket_const_right (hσ : σ.IsNondegenerate) (r : ℝ) :
    h.reducedPoissonBracket c F (fun _ ↦ r) = 0 := by
  by_cases hF : F ∈ h.reducedSmoothFunctions c
  · obtain ⟨f, hf, hfG, hF⟩ := hF
    ext q
    rw [h.reducedPoissonBracket_eq_poissonBracket_out hσ (f₂ := fun _ ↦ r) hf hfG hF
      contMDiff_const (fun _ _ ↦ rfl) (fun _ ↦ rfl), Pi.zero_apply]
    exact poissonBracket_const_right σ f r (q.out : M)
  · exact h.reducedPoissonBracket_of_notMem_left hF

/-- **Constants are central for the reduced bracket**: the bracket with a constant function on the
left is `0`. -/
@[simp]
theorem reducedPoissonBracket_const_left (hσ : σ.IsNondegenerate) (r : ℝ) :
    h.reducedPoissonBracket c (fun _ ↦ r) F = 0 := by
  rw [← h.neg_reducedPoissonBracket, h.reducedPoissonBracket_const_right hσ, neg_zero]

/-- The reduced bracket with `0` on the right is `0`. -/
@[simp]
theorem reducedPoissonBracket_zero_right (hσ : σ.IsNondegenerate) :
    h.reducedPoissonBracket c F 0 = 0 := by
  simpa only [Pi.zero_def] using h.reducedPoissonBracket_const_right hσ 0

/-- The reduced bracket with `0` on the left is `0`. -/
@[simp]
theorem reducedPoissonBracket_zero_left (hσ : σ.IsNondegenerate) :
    h.reducedPoissonBracket c 0 F = 0 := by
  simpa only [Pi.zero_def] using h.reducedPoissonBracket_const_left hσ 0

/-- The reduced bracket is additive in its first argument. -/
theorem reducedPoissonBracket_add_left (hσ : σ.IsNondegenerate)
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) :
    h.reducedPoissonBracket c (F₁ + F₂) F₃ =
      h.reducedPoissonBracket c F₁ F₃ + h.reducedPoissonBracket c F₂ F₃ := by
  by_cases hF₃ : F₃ ∈ h.reducedSmoothFunctions c
  · obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
    obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
    obtain ⟨f₃, hf₃, hf₃G, hF₃⟩ := hF₃
    ext q
    rw [Pi.add_apply, h.reducedPoissonBracket_eq_poissonBracket_out hσ (hf₁.add hf₂)
        (fun a y ↦ by simp [hf₁G, hf₂G]) (fun y ↦ by simp [hF₁, hF₂]) hf₃ hf₃G hF₃,
      h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₃ hf₃G hF₃,
      h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₂ hf₂G hF₂ hf₃ hf₃G hF₃]
    exact poissonBracket_add_left (hf₁.mdifferentiableAt (by simp))
      (hf₂.mdifferentiableAt (by simp))
  · simp only [h.reducedPoissonBracket_of_notMem_right hF₃, add_zero]

/-- The reduced bracket is additive in its second argument. -/
theorem reducedPoissonBracket_add_right (hσ : σ.IsNondegenerate)
    (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) (hF₃ : F₃ ∈ h.reducedSmoothFunctions c) :
    h.reducedPoissonBracket c F₁ (F₂ + F₃) =
      h.reducedPoissonBracket c F₁ F₂ + h.reducedPoissonBracket c F₁ F₃ := by
  rw [← h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := F₂ + F₃),
    h.reducedPoissonBracket_add_left hσ hF₂ hF₃, neg_add,
    h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := F₂),
    h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := F₃)]

/-- The reduced bracket is homogeneous in its first argument. -/
theorem reducedPoissonBracket_smul_left (hσ : σ.IsNondegenerate) (r : ℝ) :
    h.reducedPoissonBracket c (r • F₁) F₂ = r • h.reducedPoissonBracket c F₁ F₂ := by
  by_cases hF₁ : F₁ ∈ h.reducedSmoothFunctions c
  · by_cases hF₂ : F₂ ∈ h.reducedSmoothFunctions c
    · obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
      obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
      ext q
      rw [Pi.smul_apply, h.reducedPoissonBracket_eq_poissonBracket_out hσ (hf₁.const_smul r)
          (fun a y ↦ by simp [hf₁G]) (fun y ↦ by simp [hF₁]) hf₂ hf₂G hF₂,
        h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂]
      exact poissonBracket_const_smul_left r (q.out : M)
    · rw [h.reducedPoissonBracket_of_notMem_right hF₂, h.reducedPoissonBracket_of_notMem_right hF₂,
        smul_zero]
  -- If `F₁` is not smooth, then `r • F₁` is smooth only for `r = 0`.
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, zero_smul, h.reducedPoissonBracket_zero_left hσ]
  · have hrF₁ : r • F₁ ∉ h.reducedSmoothFunctions c := fun hrF₁ ↦
      hF₁ (by simpa [inv_smul_smul₀ hr] using Subalgebra.smul_mem _ hrF₁ r⁻¹)
    rw [h.reducedPoissonBracket_of_notMem_left hrF₁, h.reducedPoissonBracket_of_notMem_left hF₁,
      smul_zero]

/-- The reduced bracket is homogeneous in its second argument. -/
theorem reducedPoissonBracket_smul_right (hσ : σ.IsNondegenerate) (r : ℝ) :
    h.reducedPoissonBracket c F₁ (r • F₂) = r • h.reducedPoissonBracket c F₁ F₂ := by
  rw [← h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := r • F₂),
    h.reducedPoissonBracket_smul_left hσ, ← smul_neg,
    h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := F₂)]

/-- **The Leibniz rule** for the reduced bracket in its second argument:
`{F₁, F₂ F₃} = F₂ {F₁, F₃} + F₃ {F₁, F₂}`. -/
theorem reducedPoissonBracket_mul_right (hσ : σ.IsNondegenerate)
    (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) (hF₃ : F₃ ∈ h.reducedSmoothFunctions c) :
    h.reducedPoissonBracket c F₁ (F₂ * F₃) =
      F₂ * h.reducedPoissonBracket c F₁ F₃ + F₃ * h.reducedPoissonBracket c F₁ F₂ := by
  by_cases hF₁ : F₁ ∈ h.reducedSmoothFunctions c
  · obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
    obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
    obtain ⟨f₃, hf₃, hf₃G, hF₃⟩ := hF₃
    ext q
    -- At the representative of `q`, the factors `F₂` and `F₃` are the values of their lifts.
    have hq₂ : F₂ q = f₂ q.out := (congrArg F₂ (Quotient.out_eq q)).symm.trans (hF₂ q.out)
    have hq₃ : F₃ q = f₃ q.out := (congrArg F₃ (Quotient.out_eq q)).symm.trans (hF₃ q.out)
    rw [h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ (hf₂.mul hf₃)
        (fun a y ↦ by simp [hf₂G, hf₃G]) (fun y ↦ by simp [hF₂, hF₃]), Pi.add_apply,
      Pi.mul_apply, Pi.mul_apply,
      h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₃ hf₃G hF₃,
      h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂, hq₂, hq₃]
    exact poissonBracket_mul_right (hf₂.mdifferentiableAt (by simp))
      (hf₃.mdifferentiableAt (by simp))
  · simp only [h.reducedPoissonBracket_of_notMem_left hF₁, mul_zero, add_zero]

/-- **The Leibniz rule** for the reduced bracket in its first argument:
`{F₁ F₂, F₃} = F₁ {F₂, F₃} + F₂ {F₁, F₃}`. -/
theorem reducedPoissonBracket_mul_left (hσ : σ.IsNondegenerate)
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) :
    h.reducedPoissonBracket c (F₁ * F₂) F₃ =
      F₁ * h.reducedPoissonBracket c F₂ F₃ + F₂ * h.reducedPoissonBracket c F₁ F₃ := by
  rw [← h.neg_reducedPoissonBracket (F₁ := F₁ * F₂) (F₂ := F₃),
    h.reducedPoissonBracket_mul_right hσ hF₁ hF₂, neg_add, ← mul_neg, ← mul_neg,
    h.neg_reducedPoissonBracket (F₁ := F₂) (F₂ := F₃),
    h.neg_reducedPoissonBracket (F₁ := F₁) (F₂ := F₃)]

/-- **The Jacobi identity** for the reduced bracket,
`{F₁, {F₂, F₃}} + {F₂, {F₃, F₁}} + {F₃, {F₁, F₂}} = 0`. -/
theorem reducedPoissonBracket_jacobi (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    h.reducedPoissonBracket c F₁ (h.reducedPoissonBracket c F₂ F₃) +
        h.reducedPoissonBracket c F₂ (h.reducedPoissonBracket c F₃ F₁) +
      h.reducedPoissonBracket c F₃ (h.reducedPoissonBracket c F₁ F₂) = 0 := by
  have hnd := hσ.isNondegenerate
  by_cases hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c ∧
    F₃ ∈ h.reducedSmoothFunctions c
  · obtain ⟨⟨f₁, hf₁, hf₁G, hF₁⟩, ⟨f₂, hf₂, hf₂G, hF₂⟩, ⟨f₃, hf₃, hf₃G, hF₃⟩⟩ := hF
    obtain ⟨h₂₃, h₂₃G, H₂₃⟩ := h.poissonBracket_isLift hnd hσG hf₂ hf₂G hF₂ hf₃ hf₃G hF₃
    obtain ⟨h₃₁, h₃₁G, H₃₁⟩ := h.poissonBracket_isLift hnd hσG hf₃ hf₃G hF₃ hf₁ hf₁G hF₁
    obtain ⟨h₁₂, h₁₂G, H₁₂⟩ := h.poissonBracket_isLift hnd hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂
    ext q
    induction q using Quotient.inductionOn with | h x =>
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply,
      h.reducedPoissonBracket_mk hnd hσG hf₁ hf₁G hF₁ h₂₃ h₂₃G H₂₃,
      h.reducedPoissonBracket_mk hnd hσG hf₂ hf₂G hF₂ h₃₁ h₃₁G H₃₁,
      h.reducedPoissonBracket_mk hnd hσG hf₃ hf₃G hF₃ h₁₂ h₁₂G H₁₂]
    exact poissonBracket_jacobi hσ.isClosed (hf₁.of_le (by simp)).contMDiffAt
      (hf₂.of_le (by simp)).contMDiffAt (hf₃.of_le (by simp)).contMDiffAt
  -- If one of the functions is not smooth, every term is `0`.
  simp only [not_and_or] at hF
  rcases hF with hF | hF | hF <;>
    simp only [h.reducedPoissonBracket_of_notMem_left hF,
      h.reducedPoissonBracket_of_notMem_right hF, h.reducedPoissonBracket_zero_right hnd, add_zero]

variable (c) in
/-- **The Poisson algebra of the singular reduced space.** For a symplectic form `σ` preserved by
`G`, the reduced bracket is a Poisson bracket on the algebra `C^∞(X)` of smooth functions on
`X = μ⁻¹(O) / G`. -/
def reducedSmoothFunctionsPoissonBracket (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    PoissonBracket ℝ (h.reducedSmoothFunctions c) :=
  PoissonBracket.ofBilinear
    (LinearMap.mk₂ ℝ (fun F₁ F₂ ↦ ⟨h.reducedPoissonBracket c F₁ F₂,
        h.reducedPoissonBracket_mem (c := c) hσ.isNondegenerate hσG F₁ F₂⟩)
      (fun F₁ F₂ _ ↦ Subtype.ext <|
        h.reducedPoissonBracket_add_left (c := c) hσ.isNondegenerate F₁.property F₂.property)
      (fun r _ _ ↦ Subtype.ext <| h.reducedPoissonBracket_smul_left (c := c) hσ.isNondegenerate r)
      (fun _ F₂ F₃ ↦ Subtype.ext <|
        h.reducedPoissonBracket_add_right (c := c) hσ.isNondegenerate F₂.property F₃.property)
      (fun r _ _ ↦ Subtype.ext <|
        h.reducedPoissonBracket_smul_right (c := c) hσ.isNondegenerate r))
    (fun F ↦ Subtype.ext <| h.reducedPoissonBracket_self (c := c) F.val)
    (fun _ F₂ F₃ ↦ Subtype.ext <|
      h.reducedPoissonBracket_mul_right (c := c) hσ.isNondegenerate F₂.property F₃.property)
    (fun _ _ _ ↦ Subtype.ext <| h.reducedPoissonBracket_jacobi (c := c) hσ hσG)

/-- The Poisson bracket on `C^∞(X)` is the reduced bracket. -/
@[simp]
theorem coe_reducedSmoothFunctionsPoissonBracket_apply (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (F₁ F₂ : h.reducedSmoothFunctions c) :
    (h.reducedSmoothFunctionsPoissonBracket c hσ hσG F₁ F₂ :
        orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) =
      h.reducedPoissonBracket c F₁ F₂ := by
  simp [reducedSmoothFunctionsPoissonBracket]

end PoissonAlgebra

/-! ### The quotient by the vanishing ideal -/

section Quotient

variable (hσ : σ.IsSymplectic)
  (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)

omit [BoundarylessManifold I' M] in
variable (c) in
/-- **Passing to reduced functions**: the linear map sending an invariant smooth function `f` on
`M` to the smooth function `[x] ↦ f x` on the reduced space `X = μ⁻¹(O) / G`. -/
def toReducedSmoothFunctions :
    invariantPoissonLieSubalgebra I G hσ hσG →ₗ[ℝ] h.reducedSmoothFunctions c where
  toFun f := ⟨Quotient.lift
      (fun x : h.orbitPreimageSubMulAction c ↦ σ.poissonLieAlgebraEquiv hσ f x) fun x y hxy ↦ by
        obtain ⟨a, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hxy)
        rw [SubMulAction.val_smul]
        exact mem_invariantPoissonLieSubalgebra_iff.1 f.property a y,
    σ.poissonLieAlgebraEquiv hσ f, (σ.poissonLieAlgebraEquiv hσ f).contMDiff,
    mem_invariantPoissonLieSubalgebra_iff.1 f.property, fun _ ↦ rfl⟩
  map_add' f g := Subtype.ext <| funext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp
  map_smul' r f := Subtype.ext <| funext fun q ↦ Quotient.inductionOn q fun _ ↦ by simp

omit [BoundarylessManifold I' M] in
/-- The reduced function of `f` takes the value `f x` at the orbit of `x`. -/
@[simp]
theorem toReducedSmoothFunctions_apply_mk (f : invariantPoissonLieSubalgebra I G hσ hσG)
    (x : h.orbitPreimageSubMulAction c) :
    (h.toReducedSmoothFunctions c hσ hσG f :
        orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) (Quotient.mk _ x) =
      σ.poissonLieAlgebraEquiv hσ f x :=
  (rfl)

omit [BoundarylessManifold I' M] in
/-- Every smooth function on the reduced space is the reduced function of an invariant smooth
function. -/
theorem toReducedSmoothFunctions_surjective :
    Surjective (h.toReducedSmoothFunctions c hσ hσG) := by
  rintro ⟨F, f, hf, hfG, hF⟩
  -- The smooth function `f`, as an element of the Poisson Lie algebra.
  set p := (σ.poissonLieAlgebraEquiv hσ).symm ⟨f, hf⟩
  have hp' : σ.poissonLieAlgebraEquiv hσ p = ⟨f, hf⟩ := LinearEquiv.apply_symm_apply _ _
  have hp (y : M) : σ.poissonLieAlgebraEquiv hσ p y = f y := by
    rw [hp', ContMDiffMap.coeFn_mk]
  refine ⟨⟨p, mem_invariantPoissonLieSubalgebra_iff.2 fun a x ↦ by rw [hp, hp, hfG]⟩,
    Subtype.ext <| funext fun q ↦ Quotient.inductionOn q fun x ↦ ?_⟩
  rw [toReducedSmoothFunctions_apply_mk]
  exact (hp x).trans (hF x).symm

/-- **The kernel of passing to reduced functions is the vanishing ideal** of `μ⁻¹(O)`. -/
theorem ker_toReducedSmoothFunctions :
    LinearMap.ker (h.toReducedSmoothFunctions c hσ hσG) =
      (h.toIsMomentMap.levelVanishingLieIdeal hσ hσG
        (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))).toSubmodule := by
  ext f
  rw [LinearMap.mem_ker, LieSubmodule.mem_toSubmodule, IsMomentMap.mem_levelVanishingLieIdeal_iff]
  constructor
  · intro hf y hy
    have hfy := congrFun (congrArg Subtype.val hf)
      (Quotient.mk _ ⟨y, (Set.ext_iff.1 h.coe_orbitPreimageSubMulAction y).2 hy⟩)
    rwa [toReducedSmoothFunctions_apply_mk, Subalgebra.coe_zero, Pi.zero_apply] at hfy
  · intro hf
    refine Subtype.ext <| funext fun q ↦ Quotient.inductionOn q fun x ↦ ?_
    rw [toReducedSmoothFunctions_apply_mk, Subalgebra.coe_zero, Pi.zero_apply]
    exact hf ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction x).1 x.property)

variable (c) in
/-- **The smooth functions on the reduced space are the quotient `C^∞(M)^G / I_Z`** of the
invariant Poisson Lie subalgebra by the vanishing ideal of `Z = μ⁻¹(O)`
(`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`): passing to reduced functions
induces a linear isomorphism, which carries the Lie bracket of the quotient to the reduced bracket
(`levelVanishingLieIdealQuotientEquiv_lie`). -/
def levelVanishingLieIdealQuotientEquiv :
    (invariantPoissonLieSubalgebra I G hσ hσG ⧸
      h.toIsMomentMap.levelVanishingLieIdeal hσ hσG
        (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) ≃ₗ[ℝ]
      h.reducedSmoothFunctions c :=
  (Submodule.quotEquivOfEq _ _ (h.ker_toReducedSmoothFunctions hσ hσG).symm).trans
    ((h.toReducedSmoothFunctions c hσ hσG).quotKerEquivOfSurjective
      (h.toReducedSmoothFunctions_surjective hσ hσG))

/-- The class of `f` in `C^∞(M)^G / I_Z` is the reduced function of `f`. -/
@[simp]
theorem levelVanishingLieIdealQuotientEquiv_mk (f : invariantPoissonLieSubalgebra I G hσ hσG) :
    h.levelVanishingLieIdealQuotientEquiv c hσ hσG (LieSubmodule.Quotient.mk f) =
      h.toReducedSmoothFunctions c hσ hσG f := by
  rw [levelVanishingLieIdealQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- **The identification with `C^∞(M)^G / I_Z` is a Lie algebra isomorphism**: it carries the
Lie bracket of the quotient to the reduced Poisson bracket. -/
theorem levelVanishingLieIdealQuotientEquiv_lie
    (a b : invariantPoissonLieSubalgebra I G hσ hσG ⧸
      h.toIsMomentMap.levelVanishingLieIdeal hσ hσG
        (range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))) :
    (h.levelVanishingLieIdealQuotientEquiv c hσ hσG ⁅a, b⁆ :
        orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) =
      h.reducedPoissonBracket c (h.levelVanishingLieIdealQuotientEquiv c hσ hσG a)
        (h.levelVanishingLieIdealQuotientEquiv c hσ hσG b) := by
  obtain ⟨f, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ a
  obtain ⟨g, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ b
  have hf := (σ.poissonLieAlgebraEquiv hσ f).contMDiff
  have hg := (σ.poissonLieAlgebraEquiv hσ g).contMDiff
  have hfG := mem_invariantPoissonLieSubalgebra_iff.1 f.property
  have hgG := mem_invariantPoissonLieSubalgebra_iff.1 g.property
  ext q
  induction q using Quotient.inductionOn with | h x =>
  rw [LieSubmodule.Quotient.mk'_apply, LieSubmodule.Quotient.mk'_apply,
    ← LieSubmodule.Quotient.mk_bracket, levelVanishingLieIdealQuotientEquiv_mk,
    levelVanishingLieIdealQuotientEquiv_mk, levelVanishingLieIdealQuotientEquiv_mk,
    h.reducedPoissonBracket_mk hσ.isNondegenerate hσG hf hfG
      (h.toReducedSmoothFunctions_apply_mk hσ hσG f) hg hgG
      (h.toReducedSmoothFunctions_apply_mk hσ hσG g),
    toReducedSmoothFunctions_apply_mk, LieSubalgebra.coe_bracket, poissonLieAlgebraEquiv_lie_apply]

end Quotient

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
