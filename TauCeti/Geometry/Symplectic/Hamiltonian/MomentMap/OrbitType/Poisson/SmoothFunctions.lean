/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Decomposition
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Stratum

/-!
# The Poisson algebra of smooth functions on a singular reduced space

Let a Lie group `G` act smoothly on a symplectic manifold `(M, σ)` by symplectomorphisms, with
coadjoint-equivariant momentum map `μ : M → 𝔤*`, and let `O` be the coadjoint orbit of a value
`c ∈ 𝔤*`. The singular reduced space `X = μ⁻¹(O) / G` is in general not a manifold. Following
Arms, Cushman and Gotay, and Lerman and Sjamaar, its smooth functions are the functions `F` on `X`
whose pullback to `μ⁻¹(O)` is the restriction of a smooth `G`-invariant function `f` on `M`,
`F [x] = f x`. This file shows that they form a Poisson algebra of continuous functions on `X`:

* **The algebra.** These functions form a subalgebra `C^∞(X)` of the algebra of real functions on
  `X` (`reducedSmoothFunctions`), and each of them is continuous for the quotient topology
  (`continuous_of_mem_reducedSmoothFunctions`).
* **The bracket.** For `F₁, F₂ ∈ C^∞(X)` with invariant smooth lifts `f₁`, `f₂`, the reduced
  Poisson bracket is `{F₁, F₂} [x] = {f₁, f₂} x` (`reducedPoissonBracket`,
  `reducedPoissonBracket_mk`). It does not depend on the lifts: two lifts of `F` differ by an
  invariant function vanishing on `μ⁻¹(O)`, whose bracket with an invariant function vanishes on
  `μ⁻¹(O)` by Noether's theorem
  (`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero`).
  Nor does it depend on the point `x` of the orbit, since the bracket of invariant functions is
  invariant (`TauCeti.SmoothTwoForm.poissonBracket_smul_invariant`). The bracket of two smooth
  functions is smooth (`reducedPoissonBracket_mem`).
* **The Poisson algebra.** The reduced bracket is linear in its first argument and antisymmetric,
  hence bilinear, satisfies the Jacobi identity (`reducedPoissonBracket_jacobi`), and is a
  derivation of the product in its second argument (`reducedPoissonBracket_mul_right`, the
  Leibniz rule), hence in each.
* **The quotient description.** Passing to reduced functions identifies `C^∞(X)` with the quotient
  `C^∞(M)^G / I_Z` of the invariant Poisson Lie subalgebra by the vanishing ideal of
  `Z = μ⁻¹(O)` (`TauCeti.SmoothTwoForm.IsMomentMap.levelVanishingLieIdeal`), and the reduced bracket
  is the bracket of that Lie algebra (`levelVanishingLieIdealQuotientEquiv`,
  `levelVanishingLieIdealQuotientEquiv_lie`).
* **The strata.** For a proper action, restriction along the map `j : P / W → X` of an orbit-type
  stratum (`orbitTypeStratumMap`) takes `C^∞(X)` to smooth functions on the stratum
  (`contMDiff_comp_orbitTypeStratumMap`), and the reduced bracket to the Poisson bracket of the
  stratum's symplectic form (`reducedPoissonBracket_comp_orbitTypeStratumMap`). This is the
  condition of Lerman and Sjamaar that the inclusions of the strata be Poisson.

Up to the strata, no properness of the action and no regularity of `c` is needed.

## Main definitions

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `reducedSmoothFunctions`: the algebra `C^∞(X)` of smooth functions on `X = μ⁻¹(O) / G`.
* `reducedPoissonBracket`: the Poisson bracket of two smooth functions on `X`.
* `levelVanishingLieIdealQuotientEquiv`: the identification of `C^∞(M)^G / I_Z` with `C^∞(X)`.

## Main results

* `continuous_of_mem_reducedSmoothFunctions`: smooth functions on `X` are continuous.
* `reducedPoissonBracket_mk`: the reduced bracket is computed by any invariant smooth lifts.
* `reducedPoissonBracket_mem`: the bracket of two smooth functions on `X` is smooth.
* `reducedPoissonBracket_add_left`, `reducedPoissonBracket_smul_left`,
  `neg_reducedPoissonBracket`, `reducedPoissonBracket_jacobi`, `reducedPoissonBracket_mul_right`:
  `C^∞(X)` is a Poisson algebra.
* `levelVanishingLieIdealQuotientEquiv_lie`: the identification with `C^∞(M)^G / I_Z` carries
  the Lie bracket of the quotient to the reduced bracket.
* `contMDiff_comp_orbitTypeStratumMap`, `reducedPoissonBracket_comp_orbitTypeStratumMap`:
  restriction to an orbit-type stratum is a map of Poisson algebras into its smooth functions.

## References

* J. M. Arms, R. H. Cushman, M. J. Gotay, *A universal reduction procedure for Hamiltonian group
  actions*, in *The Geometry of Hamiltonian Systems* (T. Ratiu, ed.), MSRI Publications 22,
  Springer, 1991, 33–51.
* E. Lerman and R. Sjamaar, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422, Definition 1.12 and Theorem 2.1 (the Poisson algebra `C^∞(M)^G / I` of
  continuous functions on the reduced space).
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, Theorem 15 (the reduced space at a locally closed coadjoint orbit).
-/

public section

noncomputable section

open Function MulAction Module Set
open scoped ContDiff Manifold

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
`X = μ⁻¹(O) / G`, with smooth invariant lifts `f₁`, `f₂` to `M`, it is `[x] ↦ {f₁, f₂} x`, which
does not depend on the lifts (`reducedPoissonBracket_mk`). It is `0` when `F₁` or `F₂` is not
smooth. -/
def reducedPoissonBracket (F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ) :
    orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ :=
  open Classical in
  if hF : F₁ ∈ h.reducedSmoothFunctions c ∧ F₂ ∈ h.reducedSmoothFunctions c then
    fun q ↦ σ.poissonBracket hF.1.choose hF.2.choose (q.out : M)
  else 0

variable [BoundarylessManifold I' M]

/-- Two smooth functions agreeing on `μ⁻¹(O)` have the same Poisson bracket there with a smooth
invariant function. -/
private theorem poissonBracket_eq_of_eqOn (hσ : σ.IsNondegenerate) {f f' g : M → ℝ}
    (hf : ContMDiff I' 𝓘(ℝ) ∞ f) (hf' : ContMDiff I' 𝓘(ℝ) ∞ f') (hg : ContMDiff I' 𝓘(ℝ) ∞ g)
    (hgG : ∀ (a : G) x, g (a • x) = g x) (hff' : EqOn f f' (h.orbitPreimageSubMulAction c))
    {x : M} (hx : x ∈ h.orbitPreimageSubMulAction c) :
    σ.poissonBracket g f x = σ.poissonBracket g f' x := by
  have h0 := h.toIsMomentMap.poissonBracket_eq_zero_of_smul_invariant_of_eqOn_zero hσ
    (hg.of_le (by simp)) hgG (g := f - f')
    (S := range ((Lie.coadjointRepresentation ℝ I G).orbitMap c))
    (fun y hy ↦ sub_eq_zero.2 (hff' ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction y).2 hy)))
    ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction x).1 hx)
  rwa [poissonBracket_sub_right (hf.mdifferentiableAt (by simp))
    (hf'.mdifferentiableAt (by simp)), sub_eq_zero] at h0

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
  have heq₁ : EqOn hF.1.choose f₁ (h.orbitPreimageSubMulAction c) := fun y hy ↦
    (hG₁ ⟨y, hy⟩).symm.trans (hF₁ ⟨y, hy⟩)
  have heq₂ : EqOn hF.2.choose f₂ (h.orbitPreimageSubMulAction c) := fun y hy ↦
    (hG₂ ⟨y, hy⟩).symm.trans (hF₂ ⟨y, hy⟩)
  rw [reducedPoissonBracket, dite_eq_left hF,
    h.poissonBracket_eq_of_eqOn hσ hg₂ hf₂ hg₁ hg₁G heq₂ q.out.property, ← neg_poissonBracket,
    h.poissonBracket_eq_of_eqOn hσ hg₁ hf₁ hf₂ hf₂G heq₁ q.out.property, neg_poissonBracket]

/-- **The reduced bracket is computed by any lifts.** If `f₁` and `f₂` are smooth invariant lifts
of `F₁` and `F₂` to `M`, then `{F₁, F₂} [x] = {f₁, f₂} x` for every `x ∈ μ⁻¹(O)`. -/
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

/-- **The bracket of smooth functions on the reduced space is smooth**, with lift the bracket of
the lifts. -/
theorem reducedPoissonBracket_mem (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) :
    h.reducedPoissonBracket c F₁ F₂ ∈ h.reducedSmoothFunctions c := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  exact ⟨_, h.poissonBracket_isLift hσ hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂⟩

/-! ### The Poisson algebra -/

section PoissonAlgebra

variable {F₁ F₂ F₃ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
  (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c)
  (hF₃ : F₃ ∈ h.reducedSmoothFunctions c)

include hF₁ hF₂ hF₃

/-- The reduced bracket is additive in its first argument. -/
theorem reducedPoissonBracket_add_left (hσ : σ.IsNondegenerate) :
    h.reducedPoissonBracket c (F₁ + F₂) F₃ =
      h.reducedPoissonBracket c F₁ F₃ + h.reducedPoissonBracket c F₂ F₃ := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  obtain ⟨f₃, hf₃, hf₃G, hF₃⟩ := hF₃
  ext q
  rw [Pi.add_apply, h.reducedPoissonBracket_eq_poissonBracket_out hσ (hf₁.add hf₂)
      (fun a y ↦ by simp [hf₁G, hf₂G]) (fun y ↦ by simp [hF₁, hF₂]) hf₃ hf₃G hF₃,
    h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₃ hf₃G hF₃,
    h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₂ hf₂G hF₂ hf₃ hf₃G hF₃]
  exact poissonBracket_add_left (hf₁.mdifferentiableAt (by simp))
    (hf₂.mdifferentiableAt (by simp))

omit hF₃ in
/-- The reduced bracket is homogeneous in its first argument. -/
theorem reducedPoissonBracket_smul_left (hσ : σ.IsNondegenerate) (r : ℝ) :
    h.reducedPoissonBracket c (r • F₁) F₂ = r • h.reducedPoissonBracket c F₁ F₂ := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  ext q
  rw [Pi.smul_apply, h.reducedPoissonBracket_eq_poissonBracket_out hσ (hf₁.const_smul r)
      (fun a y ↦ by simp [hf₁G]) (fun y ↦ by simp [hF₁]) hf₂ hf₂G hF₂,
    h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂]
  exact poissonBracket_const_smul_left r (q.out : M)

omit hF₃ in
/-- **The reduced bracket is antisymmetric**, `-{F₂, F₁} = {F₁, F₂}`. -/
theorem neg_reducedPoissonBracket (hσ : σ.IsNondegenerate) :
    -h.reducedPoissonBracket c F₂ F₁ = h.reducedPoissonBracket c F₁ F₂ := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  ext q
  rw [Pi.neg_apply, h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₂ hf₂G hF₂ hf₁ hf₁G hF₁,
    h.reducedPoissonBracket_eq_poissonBracket_out hσ hf₁ hf₁G hF₁ hf₂ hf₂G hF₂]
  exact neg_poissonBracket σ f₁ f₂ (q.out : M)

/-- **The Leibniz rule** for the reduced bracket: `{F₁, F₂ F₃} = F₂ {F₁, F₃} + F₃ {F₁, F₂}`. -/
theorem reducedPoissonBracket_mul_right (hσ : σ.IsNondegenerate) :
    h.reducedPoissonBracket c F₁ (F₂ * F₃) =
      F₂ * h.reducedPoissonBracket c F₁ F₃ + F₃ * h.reducedPoissonBracket c F₁ F₂ := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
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

/-- **The Jacobi identity** for the reduced bracket,
`{F₁, {F₂, F₃}} + {F₂, {F₃, F₁}} + {F₃, {F₁, F₂}} = 0`. -/
theorem reducedPoissonBracket_jacobi (hσ : σ.IsSymplectic)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ) :
    h.reducedPoissonBracket c F₁ (h.reducedPoissonBracket c F₂ F₃) +
        h.reducedPoissonBracket c F₂ (h.reducedPoissonBracket c F₃ F₁) +
      h.reducedPoissonBracket c F₃ (h.reducedPoissonBracket c F₁ F₂) = 0 := by
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  obtain ⟨f₃, hf₃, hf₃G, hF₃⟩ := hF₃
  have hnd := hσ.isNondegenerate
  obtain ⟨h₂₃, h₂₃G, H₂₃⟩ := h.poissonBracket_isLift hnd hσG hf₂ hf₂G hF₂ hf₃ hf₃G hF₃
  obtain ⟨h₃₁, h₃₁G, H₃₁⟩ := h.poissonBracket_isLift hnd hσG hf₃ hf₃G hF₃ hf₁ hf₁G hF₁
  obtain ⟨h₁₂, h₁₂G, H₁₂⟩ := h.poissonBracket_isLift hnd hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂
  ext q
  induction q using Quotient.inductionOn with | h x =>
  rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply,
    h.reducedPoissonBracket_mk hnd hσG hf₁ hf₁G hF₁ h₂₃ h₂₃G H₂₃,
    h.reducedPoissonBracket_mk hnd hσG hf₂ hf₂G hF₂ h₃₁ h₃₁G H₃₁,
    h.reducedPoissonBracket_mk hnd hσG hf₃ hf₃G hF₃ h₁₂ h₁₂G H₁₂]
  exact hnd.poissonBracket_jacobi hσ.isClosed (hf₁.of_le (by simp)) (hf₂.of_le (by simp))
    (hf₃.of_le (by simp)) x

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
    exact congrFun (congrArg Subtype.val hf)
      (Quotient.mk _ ⟨y, (Set.ext_iff.1 h.coe_orbitPreimageSubMulAction y).2 hy⟩)
  · intro hf
    exact Subtype.ext <| funext fun q ↦ Quotient.inductionOn q fun x ↦
      hf ((Set.ext_iff.1 h.coe_orbitPreimageSubMulAction x).1 x.property)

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
      h.toReducedSmoothFunctions c hσ hσG f :=
  (rfl)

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

/-! ### Restriction to the strata -/

section Stratum

variable [ProperSMul G M] {K : Subgroup G} {d : ℕ}
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  (D : Lie.EmbeddedLieSubgroupData I
    (Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) EN)
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [ChartedSpace EP (h.orbitTypeLevelSubMulAction K d c)]
  [IsManifold 𝓘(ℝ, EP) ∞ (h.orbitTypeLevelSubMulAction K d c)]
  (hP : Manifold.IsSmoothEmbedding 𝓘(ℝ, EP) I' ∞
    (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M))

omit [BoundarylessManifold I' M] [ProperSMul G M] in
/-- If `f₁` lifts a function `F₁` on the reduced space, then on the orbit-type piece `P`, `f₁` is
`F₁ ∘ j` composed with the orbit projection onto the stratum, for the stratum map `j`. -/
private theorem comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk
    {F₁ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f₁ : M → ℝ}
    (hF₁ : ∀ x : h.orbitPreimageSubMulAction c, F₁ (Quotient.mk _ x) = f₁ x) :
    f₁ ∘ Subtype.val = (F₁ ∘ h.orbitTypeStratumMap K d c) ∘ Quotient.mk (orbitRel
      (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker)
      (h.orbitTypeLevelSubMulAction K d c)) :=
  funext fun y ↦ by rw [comp_apply, comp_apply, comp_apply, orbitTypeStratumMap_mk, hF₁]

omit [BoundarylessManifold I' M] in
/-- **Smooth functions on the reduced space restrict to smooth functions on the strata**: for
`F ∈ C^∞(X)`, the function `F ∘ j` on the stratum `P / W` is smooth, for the stratum map
`j : P / W → X`. -/
theorem contMDiff_comp_orbitTypeStratumMap
    {F₁ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, EN)
        (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
          (Lie.coadjointRepresentation ℝ I G).stabilizer c)
          (h.orbitTypeLevelSubMulAction K d c)).ker) EP) 𝓘(ℝ) ∞
      (F₁ ∘ h.orbitTypeStratumMap K d c) := by
  obtain ⟨f₁, hf₁, -, hF₁⟩ := hF₁
  exact h.contMDiff_of_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP le_rfl hf₁
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₁)

/-- **Restriction to a stratum is a Poisson map.** Let the orbit-type piece `P` of the level
`μ⁻¹(c)` have tangent spaces `ker dμ ∩ (T M)^K`, and let `η` be a nondegenerate two-form on the
stratum `P / W` with `π^* η = i^* σ`, such as the reduced symplectic form. Then for smooth
functions `F₁`, `F₂` on the reduced space `X`, restricting along the stratum map `j : P / W → X`
takes the reduced bracket to the Poisson bracket of `η`:
`{F₁, F₂} ∘ j = {F₁ ∘ j, F₂ ∘ j}_η`. -/
theorem reducedPoissonBracket_comp_orbitTypeStratumMap (hσ : σ.IsNondegenerate)
    (hσG : ∀ a : G, SmoothForm.mpullback (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ)
    (hrange : ∀ z : h.orbitTypeLevelSubMulAction K d c,
      LinearMap.range
          (mfderiv 𝓘(ℝ, EP) I' (Subtype.val : h.orbitTypeLevelSubMulAction K d c → M)
            z).toLinearMap =
        LinearMap.ker (h.differential (z : M)) ⊓ fixedTangentSubspace I' K (z : M))
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c) :
    letI := D.chartedSpace
    haveI := D.lieGroup
    letI := h.orbitTypeStratumChartedSpace K d c D hP
    haveI := h.isManifold_orbitTypeStratum D hP
    ∀ η : SmoothTwoForm
        𝓘(ℝ, ProperSMul.QuotientModelSpace (Subgroup.QuotientModelSpace 𝓘(ℝ, EN)
          (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
            (Lie.coadjointRepresentation ℝ I G).stabilizer c)
            (h.orbitTypeLevelSubMulAction K d c)).ker) EP)
        (orbitRel.Quotient
          (↥(Subgroup.normalizer (K : Set G) ⊓ (Lie.coadjointRepresentation ℝ I G).stabilizer c) ⧸
            (toPermHom ↥(Subgroup.normalizer (K : Set G) ⊓
              (Lie.coadjointRepresentation ℝ I G).stabilizer c)
              (h.orbitTypeLevelSubMulAction K d c)).ker)
          (h.orbitTypeLevelSubMulAction K d c)),
      η.IsNondegenerate →
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_orbitTypeStratum D hP).contMDiff η =
        SmoothForm.mpullback Subtype.val hP.contMDiff σ →
      h.reducedPoissonBracket c F₁ F₂ ∘ h.orbitTypeStratumMap K d c =
        η.poissonBracket (F₁ ∘ h.orbitTypeStratumMap K d c)
          (F₂ ∘ h.orbitTypeStratumMap K d c) := by
  let := D.chartedSpace
  have := D.lieGroup
  let := h.orbitTypeStratumChartedSpace K d c D hP
  have := h.isManifold_orbitTypeStratum D hP
  intro η hη hπ
  obtain ⟨f₁, hf₁, hf₁G, hF₁⟩ := hF₁
  obtain ⟨f₂, hf₂, hf₂G, hF₂⟩ := hF₂
  -- On the piece, `{f₁, f₂}` is the bracket for `η` of the reduced functions `F₁ ∘ j`, `F₂ ∘ j`.
  have key := h.poissonBracket_comp_coe_eq_comp_quotientMk_orbitTypeStratum D hP hσ
    (fun k _ ↦ hσG k) hrange (hf₁.of_le (by simp)) (hf₂.of_le (by simp)) hf₂G
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₁)
    (h.comp_coe_eq_comp_orbitTypeStratumMap_comp_quotientMk hF₂) η hη hπ
  funext q
  induction q using Quotient.inductionOn with | h y =>
  rw [comp_apply, orbitTypeStratumMap_mk,
    h.reducedPoissonBracket_mk hσ hσG hf₁ hf₁G hF₁ hf₂ hf₂G hF₂]
  exact congrFun key y

end Stratum

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
