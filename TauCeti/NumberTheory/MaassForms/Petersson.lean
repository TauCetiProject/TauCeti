/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.DirichletDomain
public import TauCeti.NumberTheory.MaassForms.Automorphic
public import TauCeti.NumberTheory.MaassForms.CuspIntegral
public import TauCeti.NumberTheory.Modular.Orbits
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Finite
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-!
# Square-integrability and the Petersson inner product at weight `0`

A Maass form of level `N` and nebentypus `χ` is square-integrable on `Γ₀(N) \ ℍ`, and the
Hilbert-space structure on such forms is the Petersson inner product
`⟨f, g⟩ = ∫_F f * conj g dμ` over a fundamental domain `F`, with `dμ = dx dy / y²`. This file
sets up both at weight `0`.

The group whose fundamental domains are used is the *effective* image
`PΓ₀(N) = gamma0PSL N` of `Γ₀(N)` in `PSL(2, ℝ)`, not `Γ₀(N)` itself: `-I ∈ Γ₀(N)` acts trivially
on `ℍ`, so no subset of `ℍ` is a fundamental domain for `Γ₀(N)`. Both groups have the same orbits,
and each of its fundamental domains has area `[SL(2, ℤ) : Γ₀(N)] · π / 3`
(`CongruenceSubgroup.quotientVolume_Gamma0_univ`,
`TauCeti.CongruenceSubgroup.volume_dirichletDomain_gamma0PSL`).

For a function `f` automorphic with nebentypus `χ`, the norm `‖f‖` is invariant under
`PΓ₀(N)`, since `|χ(d)| = 1` at every unit `d`; hence square-integrability on one fundamental
domain is square-integrability on every other (`IsAutomorphic.isSquareIntegrable_iff`), and for
`f`, `g` automorphic with the same nebentypus the integral of `f * conj g` is the same over every
fundamental domain (`IsAutomorphic.petersson_eq_setIntegral`). To have a definite value for every
pair of functions, `petersson N f g` integrates over one fixed fundamental domain, the Dirichlet
domain of `PΓ₀(N)` centred at `2i`. This is a fundamental domain because `2i` lies in the
interior of the standard fundamental domain (`TauCeti.ModularGroup.twoI_mem_fdo`), so the same
centre works at every level
(`TauCeti.CongruenceSubgroup.isFundamentalDomain_dirichletDomain_gamma0PSL`), with area
`[SL(2, ℤ) : Γ₀(N)] · π / 3`.

The product is homogeneous in the first slot and conjugate-homogeneous in the second, additive in
each slot when the integrands `f * conj g` are integrable on the domain (as they are for
a.e.-strongly measurable square-integrable automorphic functions), conjugate-symmetric, and
positive definite on continuous square-integrable automorphic functions; it is invariant under
every element of `PSL(2, ℝ)` normalizing `PΓ₀(N)`, such as the image of the scaled Fricke matrix
`[0, -1/√N; √N, 0]`.

## Main definitions

* `TauCeti.MaassForms.IsSquareIntegrable N f`: `|f|²` is integrable over some measurable
  fundamental domain of `PΓ₀(N)`.
* `TauCeti.MaassForms.petersson N f g`: the integral of `f * conj g` over the Dirichlet domain of
  `PΓ₀(N)` centred at `2i`, that is, the weight-`0` pairing `UpperHalfPlane.peterssonInner 0`
  of `g` and `f` over that domain.

## Main results

* `TauCeti.MaassForms.IsAutomorphic.isSquareIntegrable_iff`: for an automorphic function,
  square-integrability over any one fundamental domain is square-integrability.
* `TauCeti.MaassForms.IsSquareIntegrable.of_dvd`: square-integrability of an automorphic function
  persists under raising the level.
* `TauCeti.MaassForms.IsSquareIntegrable.memLp`,
  `TauCeti.MaassForms.IsSquareIntegrable.integrableOn_mul_conj`: a measurable square-integrable
  automorphic function is in `L²` of every fundamental domain, so the Petersson integrand of two
  of them is integrable.
* `TauCeti.MaassForms.IsSquareIntegrable.lintegral_smul_pt_lt_top`: a square-integrable
  automorphic function is square-integrable over the strip `{0 ≤ x < w, y > w}` in the coordinate
  of every cusp, where `w` is the width of the cusp.
* `TauCeti.MaassForms.IsAutomorphic.petersson_eq_setIntegral`: the Petersson product of two
  automorphic functions with the same nebentypus may be computed on any fundamental domain.
* `TauCeti.MaassForms.petersson_const_const`: the Petersson product of constants `c` and `d` is
  `c` times the conjugate of `d`, times the covolume `[SL(2, ℤ) : Γ₀(N)] · π / 3`; at level `1`
  the constant `1` has squared norm `π / 3`.
* `TauCeti.MaassForms.IsAutomorphic.petersson_self_eq_zero_iff`: positive definiteness on
  continuous square-integrable automorphic functions.
* `TauCeti.MaassForms.IsAutomorphic.petersson_comp_smul`: invariance under the normalizer of
  `PΓ₀(N)` in `PSL(2, ℝ)`.

## References

* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics
  **53**, AMS, 2002, §§2.1–2.2 and 3.1 (fundamental domains, the invariant measure, and the inner
  product on automorphic functions).
* A. R. Booker, M. Lee and A. Strömbergsson, *Twist-minimal trace formulas and the Selberg
  eigenvalue conjecture*, J. London Math. Soc. **102** (2020), arXiv:1803.06016, §1.1.
-/

public section

open Complex MeasureTheory MulAction Set UpperHalfPlane CongruenceSubgroup
  TauCeti.CongruenceSubgroup
open scoped MatrixGroups ComplexConjugate Pointwise ENNReal
open TauCeti.ModularGroup (twoI_mem_fdo)

namespace TauCeti.MaassForms

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f g h : ℍ → ℂ}

/-! ### Invariance of `|f|` and of `f * conj g` -/

/-- **The absolute value of an automorphic function is `PΓ₀(N)`-invariant**, since the
nebentypus has absolute value `1` on units. -/
theorem IsAutomorphic.norm_apply_smul (hf : IsAutomorphic N χ f) {g : PSL(2, ℝ)}
    (hg : g ∈ gamma0PSL N) (z : ℍ) : ‖f (g • z)‖ = ‖f z‖ := by
  obtain ⟨γ, hγ, rfl⟩ := mem_gamma0PSL.mp hg
  rw [sl2zToPSL2R_smul, hf.apply_smul hγ, norm_mul, χ.norm_apply_one_one_of_mem_Gamma0 hγ, one_mul]

/-- **The support of an automorphic function is `PΓ₀(N)`-invariant**, since its absolute value
is (`IsAutomorphic.norm_apply_smul`). -/
theorem IsAutomorphic.smul_setOf_ne_zero (hf : IsAutomorphic N χ f) {σ : PSL(2, ℝ)}
    (hσ : σ ∈ gamma0PSL N) : σ • {z | f z ≠ 0} = {z | f z ≠ 0} := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, ← norm_ne_zero_iff,
    hf.norm_apply_smul (inv_mem hσ), norm_ne_zero_iff]

/-- **For automorphic `f` and `g` with the same nebentypus, `f * conj g` is
`PΓ₀(N)`-invariant**: the factors `χ(d)` and `conj χ(d)` multiply to `|χ(d)|² = 1`. -/
theorem IsAutomorphic.mul_conj_apply_smul (hf : IsAutomorphic N χ f) (hg : IsAutomorphic N χ g)
    {σ : PSL(2, ℝ)} (hσ : σ ∈ gamma0PSL N) (z : ℍ) :
    f (σ • z) * conj (g (σ • z)) = f z * conj (g z) := by
  obtain ⟨γ, hγ, rfl⟩ := mem_gamma0PSL.mp hσ
  rw [sl2zToPSL2R_smul, hf.apply_smul hγ, hg.apply_smul hγ, map_mul,
    mul_mul_mul_comm, RCLike.mul_conj, χ.norm_apply_one_one_of_mem_Gamma0 hγ]
  simp

/-! ### Square-integrability -/

variable (N) in
/-- **Square-integrability on `Γ₀(N) \ ℍ`**: `|f|²` is integrable, for the invariant measure
`dx dy / y²`, over some measurable fundamental domain of the effective group `PΓ₀(N)`. For an
automorphic `f` the choice of fundamental domain does not matter
(`IsAutomorphic.isSquareIntegrable_iff`). -/
def IsSquareIntegrable (f : ℍ → ℂ) : Prop :=
  ∃ F : Set ℍ, IsFundamentalDomain (gamma0PSL N) F ∧ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F

theorem isSquareIntegrable_iff :
    IsSquareIntegrable N f ↔
      ∃ F : Set ℍ, IsFundamentalDomain (gamma0PSL N) F ∧ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F :=
  Iff.rfl

/-- **Square-integrability of an automorphic function on a given fundamental domain**: for `f`
automorphic with any nebentypus and any measurable fundamental domain `F` of `PΓ₀(N)`, `f` is
square-integrable exactly when `|f|²` is integrable over `F`. -/
theorem IsAutomorphic.isSquareIntegrable_iff (hf : IsAutomorphic N χ f) {F : Set ℍ}
    (hF : IsFundamentalDomain (gamma0PSL N) F) :
    IsSquareIntegrable N f ↔ IntegrableOn (fun z ↦ ‖f z‖ ^ 2) F := by
  have hinv (g : gamma0PSL N) (z : ℍ) : ‖f (g • z)‖ ^ 2 = ‖f z‖ ^ 2 := by
    rw [Subgroup.smul_def, hf.norm_apply_smul g.property]
  exact ⟨fun ⟨F', hF', h⟩ ↦ (hF'.integrableOn_iff hF hinv).mp h, fun h ↦ ⟨F, hF, h⟩⟩

@[simp]
theorem isSquareIntegrable_zero : IsSquareIntegrable N 0 :=
  ⟨_, isFundamentalDomain_dirichletDomain_gamma0PSL twoI_mem_fdo, by simp⟩

/-- At positive level every constant is square-integrable: `Γ₀(N) \ ℍ` has finite area. -/
theorem isSquareIntegrable_const [NeZero N] (c : ℂ) : IsSquareIntegrable N fun _ ↦ c := by
  refine ⟨_, isFundamentalDomain_dirichletDomain_gamma0PSL twoI_mem_fdo,
    integrableOn_const ?_⟩
  rw [volume_dirichletDomain_gamma0PSL twoI_mem_fdo]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem IsSquareIntegrable.const_smul (hf : IsSquareIntegrable N f) (c : ℂ) :
    IsSquareIntegrable N (c • f) := by
  obtain ⟨F, hF, h⟩ := hf
  refine ⟨F, hF, ?_⟩
  simpa [norm_mul, mul_pow, IntegrableOn] using h.const_mul (‖c‖ ^ 2)

/-- **A square-integrable automorphic function lies in `L²` of every fundamental domain**, when it
is almost everywhere strongly measurable. -/
theorem IsSquareIntegrable.memLp (hf : IsSquareIntegrable N f) (hfa : IsAutomorphic N χ f)
    (hfm : AEStronglyMeasurable f) {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    MemLp f 2 (volume.restrict F) :=
  (memLp_two_iff_integrable_sq_norm hfm.restrict).mpr ((hfa.isSquareIntegrable_iff hF).mp hf)

/-- **Sums of square-integrable functions are square-integrable**, for almost everywhere strongly
measurable `f` and `g`, with `f` automorphic so that both can be integrated over a common
fundamental domain. -/
theorem IsSquareIntegrable.add (hf : IsSquareIntegrable N f) (hg : IsSquareIntegrable N g)
    (hfa : IsAutomorphic N χ f) (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g) :
    IsSquareIntegrable N (f + g) := by
  obtain ⟨F, hF, hg2⟩ := hg
  refine ⟨F, hF, (memLp_two_iff_integrable_sq_norm (hfm.add hgm).restrict).mp ?_⟩
  exact (hf.memLp hfa hfm hF).add ((memLp_two_iff_integrable_sq_norm hgm.restrict).mpr hg2)

/-- **`f * conj g` is integrable on every fundamental domain** for square-integrable, almost
everywhere strongly measurable automorphic `f` and `g`, whose nebentypes may differ: on a
fundamental domain both lie in `L²`, and the product of two `L²` functions is integrable. -/
theorem IsSquareIntegrable.integrableOn_mul_conj {χ' : DirichletCharacter ℂ N}
    (hf : IsSquareIntegrable N f) (hg : IsSquareIntegrable N g) (hfa : IsAutomorphic N χ f)
    (hga : IsAutomorphic N χ' g) (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g)
    {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    IntegrableOn (fun z ↦ f z * conj (g z)) F := by
  simpa [IntegrableOn, Pi.mul_def, Pi.star_def, Complex.star_def] using
    (hf.memLp hfa hfm hF).integrable_mul (hg.memLp hga hgm hF).star

/-- **Square-integrability persists under raising the level**: if `f` is automorphic of level `M`
and square-integrable at level `M`, then it is square-integrable at every positive multiple `N` of
`M`. A fundamental domain of `PΓ₀(N)` is tiled by the finitely many translates `g • F`, over coset
representatives `g` of `PΓ₀(N)` in `PΓ₀(M)`, of one `F` of `PΓ₀(M)`, and `|f|²` is
`PΓ₀(M)`-invariant. -/
theorem IsSquareIntegrable.of_dvd [NeZero N] {M : ℕ} {χ' : DirichletCharacter ℂ M}
    (hf : IsSquareIntegrable M f) (hfa : IsAutomorphic M χ' f) (h : M ∣ N) :
    IsSquareIntegrable N f := by
  obtain ⟨F, hF, hint⟩ := hf
  let G := gamma0PSL M
  let H := (gamma0PSL N).subgroupOf G
  have hU := isFundamentalDomain_subgroupOf_iff.1
    ((hF : IsFundamentalDomain G F).subgroup_iUnion_out_inv_smul H)
  rw [inf_eq_left.mpr (gamma0PSL_le_of_dvd h)] at hU
  refine ⟨_, hU, integrableOn_finite_iUnion.mpr fun q ↦ ?_⟩
  -- each tile is the image of `F` under an element `g` of `PΓ₀(M)`, which preserves `|f|²`
  let g : G := (q.out : G)⁻¹
  have hg : (q.out : G)⁻¹ • F = ((g : PSL(2, ℝ)) • ·) '' F := by
    ext z
    simp [g, Set.mem_smul_set, Subgroup.smul_def]
  rw [hg, (measurePreserving_smul (g : PSL(2, ℝ)) volume).integrableOn_image
    (measurableEmbedding_const_smul _)]
  have hinv : (fun z ↦ ‖f z‖ ^ 2) ∘ ((g : PSL(2, ℝ)) • ·) = fun z ↦ ‖f z‖ ^ 2 :=
    funext fun z ↦ by simp only [Function.comp_apply, hfa.norm_apply_smul g.property]
  rwa [hinv]

/-- **A square-integrable automorphic function is square-integrable near every cusp**: over the
strip `{0 ≤ x < w, y > w}` in the coordinate `x + iy` of the cusp `σ ∞` of width `w`, the integral
of `|f|² dx dy / y²` is finite. -/
theorem IsSquareIntegrable.lintegral_smul_pt_lt_top [NeZero N] (hf : IsSquareIntegrable N f)
    (hfa : IsAutomorphic N χ f) (σ : SL(2, ℤ)) :
    ∫⁻ y in Ioi (cuspWidthGamma0 N σ : ℝ), ENNReal.ofReal (y ^ 2)⁻¹ *
      ∫⁻ x in Ico (0 : ℝ) (cuspWidthGamma0 N σ), ‖f (σ • pt x y)‖ₑ ^ 2 < ∞ := by
  obtain ⟨F, hF, hint⟩ := isSquareIntegrable_iff.mp hf
  set w : ℝ := (cuspWidthGamma0 N σ : ℝ)
  have hinv (g : gamma0PSL N) (z : ℍ) : ‖f (g • z)‖ = ‖f z‖ := by
    rw [Subgroup.smul_def, hfa.norm_apply_smul g.property]
  obtain ⟨D, hDσ, hDw⟩ : ∃ D : (gamma0PSL N).CuspDatum,
      D.scaling = (sl2zToPSL2R σ)⁻¹ ∧ D.width = w := by
    rw [gamma0PSL_def]
    exact ⟨cuspDatumGamma0 N σ, cuspDatumGamma0_scaling N σ, cuspDatumGamma0_width N σ⟩
  have hle := hF.setLIntegral_le_of_pairwise_aedisjoint
    (Subgroup.CuspDatum.measurableSet_horodiscStrip D w).nullMeasurableSet
    ((Subgroup.CuspDatum.pairwise_disjoint_smul_horodiscStrip D hDw.le).mono
      fun _ _ h ↦ h.aedisjoint) (f := fun z ↦ ‖f z‖ₑ ^ 2)
    fun g z ↦ by rw [← ofReal_norm, hinv, ofReal_norm]
  have hfin : ∫⁻ z in F, ‖f z‖ₑ ^ 2 < ∞ := by
    simpa [HasFiniteIntegral, eNorm_pow] using hint.2
  -- in the coordinate `σ⁻¹ z` the horodisc strip is the vertical strip over one period
  have hstrip : ∫⁻ z in Subgroup.CuspDatum.horodiscStrip D w, ‖f z‖ₑ ^ 2 =
      ∫⁻ z in {z : ℍ | z.re ∈ Ico 0 w ∧ w < z.im}, ‖f (σ • z)‖ₑ ^ 2 := by
    rw [Subgroup.CuspDatum.horodiscStrip_eq_inv_smul, hDσ, hDw, inv_inv, ← image_smul,
      ← (measurePreserving_smul (sl2zToPSL2R σ) volume).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _)]
    simp only [sl2zToPSL2R_smul]
  -- `|f|²` is invariant and measurable on a fundamental domain, hence measurable
  have hsq : AEStronglyMeasurable fun z ↦ ‖f z‖ ^ 2 :=
    hF.aestronglyMeasurable_of_restrict (fun g z ↦ by rw [hinv]) hint.aestronglyMeasurable
  have hm : AEMeasurable fun z : ℍ ↦ ‖f (σ • z)‖ₑ ^ 2 := by
    simpa only [Function.comp_def, eNorm_pow, eNorm_norm] using
      (hsq.comp_measurePreserving (measurePreserving_smul σ volume)).eNorm
  have h := hstrip ▸ hle.trans_lt hfin
  rw [setLIntegral_setOf_re_mem_and_lt_im measurableSet_Ico (Nat.cast_nonneg _) hm] at h
  simpa only [pt_def] using h

/-! ### The Petersson inner product -/

variable (N) in
/-- **The Petersson inner product at weight `0`**, `⟨f, g⟩ = ∫_F f * conj g dμ` over the Dirichlet
domain `F` of `PΓ₀(N)` centred at `2i`, for the invariant measure `dμ = dx dy / y²` and with no
normalization by the covolume (`petersson_eq_integral`). It is homogeneous in `f` and
conjugate-homogeneous in `g` (`petersson_smul_left`, `petersson_smul_right`), and additive in each
slot when the integrands are integrable on `F` (`petersson_add_left`, `petersson_add_right`), as
they are for a.e.-strongly measurable square-integrable automorphic functions; so it is the
weight-`0` pairing `UpperHalfPlane.peterssonInner 0 F` with its arguments swapped, since that
pairing is conjugate-homogeneous in its first argument. For automorphic `f` and `g` with the same
nebentypus the integral is the same over every measurable fundamental domain of
`PΓ₀(N)` (`IsAutomorphic.petersson_eq_setIntegral`). -/
noncomputable def petersson (f g : ℍ → ℂ) : ℂ :=
  peterssonInner 0 (dirichletDomain (gamma0PSL N) twoI) g f

variable (N) in
theorem petersson_def (f g : ℍ → ℂ) :
    petersson N f g = peterssonInner 0 (dirichletDomain (gamma0PSL N) twoI) g f := (rfl)

variable (N) in
/-- **The Petersson product as an integral**: `⟨f, g⟩ = ∫_F f * conj g dμ` over the Dirichlet
domain `F` of `PΓ₀(N)` centred at `2i`. -/
theorem petersson_eq_integral (f g : ℍ → ℂ) :
    petersson N f g = ∫ z in dirichletDomain (gamma0PSL N) twoI, f z * conj (g z) := by
  rw [petersson_def, peterssonInner_def, petersson_zero_weight]

/-- **Independence of the fundamental domain.** For `f` and `g` automorphic with the same
nebentypus, the Petersson product is the integral of `f * conj g` over any measurable
fundamental domain of `PΓ₀(N)`. -/
theorem IsAutomorphic.petersson_eq_setIntegral (hf : IsAutomorphic N χ f)
    (hg : IsAutomorphic N χ g) {F : Set ℍ} (hF : IsFundamentalDomain (gamma0PSL N) F) :
    petersson N f g = ∫ z in F, f z * conj (g z) := by
  rw [petersson_eq_integral]
  exact (isFundamentalDomain_dirichletDomain_gamma0PSL twoI_mem_fdo).setIntegral_eq hF
    fun σ z ↦ by
    rw [Subgroup.smul_def, hf.mul_conj_apply_smul hg σ.property]

/-- **Conjugate symmetry**: `conj ⟨f, g⟩ = ⟨g, f⟩`. -/
@[simp]
theorem petersson_conj_symm (f g : ℍ → ℂ) : conj (petersson N f g) = petersson N g f :=
  peterssonInner_conj_symm 0 _ f g

@[simp]
theorem petersson_zero_left (g : ℍ → ℂ) : petersson N 0 g = 0 :=
  peterssonInner_zero_right 0 _ g

@[simp]
theorem petersson_zero_right (f : ℍ → ℂ) : petersson N f 0 = 0 :=
  peterssonInner_zero_left 0 _ f

@[simp]
theorem petersson_smul_left (c : ℂ) (f g : ℍ → ℂ) :
    petersson N (c • f) g = c * petersson N f g :=
  peterssonInner_smul_right 0 _ c g f

@[simp]
theorem petersson_smul_right (c : ℂ) (f g : ℍ → ℂ) :
    petersson N f (c • g) = conj c * petersson N f g :=
  peterssonInner_smul_left 0 _ c g f

/-- **Additivity in the first slot**, when `f₁ * conj g` and `f₂ * conj g` are integrable on the
Dirichlet domain, as they are for a.e.-strongly measurable square-integrable automorphic functions
(`IsSquareIntegrable.integrableOn_mul_conj`). -/
theorem petersson_add_left {f₁ f₂ : ℍ → ℂ}
    (h₁ : IntegrableOn (fun z ↦ f₁ z * conj (g z)) (dirichletDomain (gamma0PSL N) twoI))
    (h₂ : IntegrableOn (fun z ↦ f₂ z * conj (g z)) (dirichletDomain (gamma0PSL N) twoI)) :
    petersson N (f₁ + f₂) g = petersson N f₁ g + petersson N f₂ g := by
  rw [← petersson_zero_weight] at h₁ h₂
  exact peterssonInner_add_right 0 _ g f₁ f₂ h₁ h₂

/-- **Additivity in the second slot**, when `f * conj g₁` and `f * conj g₂` are integrable on the
Dirichlet domain. -/
theorem petersson_add_right {g₁ g₂ : ℍ → ℂ}
    (h₁ : IntegrableOn (fun z ↦ f z * conj (g₁ z)) (dirichletDomain (gamma0PSL N) twoI))
    (h₂ : IntegrableOn (fun z ↦ f z * conj (g₂ z)) (dirichletDomain (gamma0PSL N) twoI)) :
    petersson N f (g₁ + g₂) = petersson N f g₁ + petersson N f g₂ := by
  rw [← petersson_zero_weight] at h₁ h₂
  exact peterssonInner_add_left 0 _ g₁ g₂ f h₁ h₂

/-- **The Petersson norm**: `⟨f, f⟩` is the real number `∫_F |f|² dμ`. -/
theorem petersson_self (f : ℍ → ℂ) :
    petersson N f f = ((∫ z in dirichletDomain (gamma0PSL N) twoI, ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  simp [petersson_def, peterssonInner_self_eq_ofReal, normSq_eq_norm_sq]

theorem re_petersson_self_nonneg (f : ℍ → ℂ) : 0 ≤ (petersson N f f).re :=
  peterssonInner_self_re_nonneg 0 _ f

/-- **The Petersson product of two constants** `c` and `d` is `c` times the conjugate of `d`,
times the covolume `[SL(2, ℤ) : Γ₀(N)] · π / 3`. In particular the constant `1` has squared norm
`π / 3` at level `1` (`petersson_one_one_level_one`). -/
theorem petersson_const_const [NeZero N] (c d : ℂ) :
    petersson N (fun _ ↦ c) (fun _ ↦ d) = c * conj d * ((Gamma0 N).index * Real.pi / 3 : ℝ) := by
  simp [petersson_eq_integral, Measure.real, volume_dirichletDomain_gamma0PSL twoI_mem_fdo,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi / 3)]
  ring

/-- **The area of the level-one quotient as a Petersson norm**: at level `1` the constant `1` has
squared norm `π / 3`. -/
theorem petersson_one_one_level_one :
    petersson 1 (fun _ ↦ 1) (fun _ ↦ 1) = (Real.pi / 3 : ℝ) := by
  rw [petersson_const_const, Gamma0_one_top, Subgroup.index_top]
  simp [div_eq_mul_inv]

/-- **Positive definiteness**: a continuous square-integrable automorphic function has Petersson
norm `0` only if it vanishes identically. -/
theorem IsAutomorphic.petersson_self_eq_zero_iff (hf : IsAutomorphic N χ f) (hfc : Continuous f)
    (hf2 : IsSquareIntegrable N f) : petersson N f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ petersson_zero_left 0⟩
  have hF := isFundamentalDomain_dirichletDomain_gamma0PSL twoI_mem_fdo (N := N)
  have hint := (hf.isSquareIntegrable_iff hF).mp hf2
  rw [petersson_self, ofReal_eq_zero, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ by positivity) hint] at h
  -- the set where `f` does not vanish is `PΓ₀(N)`-invariant and null on a fundamental domain
  have hnull : volume {z | f z ≠ 0} = 0 := by
    refine hF.measure_zero_of_invariant _ (fun σ ↦ hf.smul_setOf_ne_zero σ.property) ?_
    rw [← Measure.restrict_apply (isOpen_ne_fun hfc continuous_const).measurableSet]
    exact measure_mono_null (fun z hz ↦ by simpa using hz) (ae_iff.mp h)
  exact (hfc.ae_eq_iff_eq volume continuous_zero).mp (ae_iff.mpr (by simpa using hnull))

/-- **Invariance under the normalizer.** If `σ ∈ PSL(2, ℝ)` normalizes `PΓ₀(N)`, the Petersson
product of two automorphic functions with the same nebentypus is unchanged by composing both
with `σ`. -/
theorem IsAutomorphic.petersson_comp_smul (hf : IsAutomorphic N χ f) (hg : IsAutomorphic N χ g)
    {σ : PSL(2, ℝ)} (hσ : ConjAct.toConjAct σ • gamma0PSL N = gamma0PSL N) :
    petersson N (fun z ↦ f (σ • z)) (fun z ↦ g (σ • z)) = petersson N f g := by
  have hF := isFundamentalDomain_dirichletDomain_gamma0PSL twoI_mem_fdo (N := N)
  have hσF : IsFundamentalDomain (gamma0PSL N) (σ • dirichletDomain (gamma0PSL N) twoI) :=
    hF.smul_of_eq_conjAct_pointwise_smul
      (measurePreserving_smul σ⁻¹ volume).quasiMeasurePreserving hσ.symm
  rw [hf.petersson_eq_setIntegral hg hσF, petersson_eq_integral, ← image_smul,
    (measurePreserving_smul σ volume).setIntegral_image_emb (measurableEmbedding_const_smul σ)]

end TauCeti.MaassForms
