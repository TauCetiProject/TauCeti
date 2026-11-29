/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Levels cut out by reduction at a family of places

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)` its finite adelic unitary group and
`K₀ = G_f ∩ GL_n(Ô)` (`TauCeti.integralAdelicUnitaryGroup`). At a finite place `w` with ring of
integers `𝒪_w` and residue field `k_w`, the component `g_w` of `g ∈ K₀` lies in `GL_n(𝒪_w)`
(`TauCeti.integralAdelicUnitaryGroup.integralProj`), and reducing it modulo the maximal ideal gives
a homomorphism `K₀ → GL_n(k_w)`. For any family `w : σ → HeightOneSpectrum (𝓞 E)` of finite places
this gives the **reduction**

`red : K₀ → ∏ᵢ GL_n(k_{wᵢ})`,

and for a subgroup `H` of the product the **level cut out by `H`** is `K_H = red⁻¹(H)`, read as a
subgroup of `G_f`. These are the levels of algebraic modular forms with prescribed behaviour at a
family of places: a character of `H` gives a character of `K_H` through `red`.

When the places are pairwise distinct and no `wᵢ` is conjugate to any `wⱼ` (so in particular every
`wᵢ` is split), the reduction is surjective — without assuming the family is finite — already on
the elements of `K₀` supported on the places `wᵢ` and their conjugates: we choose integral lifts
independently at each `wᵢ`, place their conjugate inverse transposes at `conj wᵢ`, and put `1`
elsewhere. Hence the index of `K_H` in `K₀` is the index of `H` in `∏ᵢ GL_n(k_{wᵢ})`.

For finitely many places, `K_H` is a level (an open subgroup of `K₀`): it contains the principal
level `K(N)` (`TauCeti.principalUnitaryLevel`) of every ideal `N` contained in all the `wᵢ`. It
also contains every element of `K₀` that is trivial at all the `wᵢ`.

## Main definitions

* `TauCeti.integralAdelicUnitaryGroup.residueProj E ι w`: the reduction `K₀ → GL_n(k_w)`.
* `TauCeti.integralAdelicUnitaryGroup.residuePi E ι w`: for a family of places `w : σ → _`, the
  reduction `K₀ → ∏ᵢ GL_n(k_{wᵢ})`.
* `TauCeti.residueLevel E ι w H`: the level `K_H = red⁻¹(H)`, as a subgroup of `G_f`.

## Main results

* `TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_integralProj_eq`: for any family of
  places pairwise distinct and pairwise non-conjugate, every family of local integral matrices
  `kᵢ ∈ GL_n(𝒪_{wᵢ})` lifts to `g ∈ K₀` supported on the places and their conjugates.
* `TauCeti.integralAdelicUnitaryGroup.exists_mem_supportedOn_residuePi_eq`,
  `TauCeti.integralAdelicUnitaryGroup.residuePi_surjective`: under the same hypotheses, the
  reduction is surjective, already on the elements supported on the places and their conjugates.
* `TauCeti.relIndex_residueLevel`: under the same hypotheses, `[K₀ : K_H] = [∏ᵢ GL_n(k_{wᵢ}) : H]`.
* `TauCeti.principalUnitaryLevel_le_residueLevel`: `K(N) ⊆ K_H` when `N ⊆ wᵢ` for every `i`.
* `TauCeti.isUnitaryLevel_residueLevel`: for a family with finite range, `K_H` is a level.
* `TauCeti.inf_supportedOn_compl_le_residueLevel`: `K_H` contains the elements of `K₀` trivial at
  every `wᵢ`.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 5.
* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), 61–93.

## Attribution

The reduction at a family of places and the levels it cuts out follow `New.levelOf`,
`New.isOpen_levelOf`, `New.exists_reduceFamily_eq`, `New.relIndex_levelOf` and
`New.inf_trivialOn_le_levelOf` in the file `src/Lib/Adelic/Unitary/CongruenceLevels.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
open IsLocalRing
open scoped NumberField.AdeleRing WithZero

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace integralAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

/-! ### Reduction at a place and at a family of places -/

variable (E ι) in
/-- The **reduction** `K₀ → GL_n(k_w)` at a finite place `w`: the integral component `g_w` modulo
the maximal ideal of `𝒪_w`. -/
def residueProj (w : HeightOneSpectrum (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* GL ι (ResidueField (w.adicCompletionIntegers E)) :=
  (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))).comp (integralProj E ι w)

/-- The reduction at `w` is the reduction of the integral component at `w`. -/
theorem residueProj_apply (w : HeightOneSpectrum (𝓞 E)) (g : integralAdelicUnitaryGroup E ι) :
    residueProj E ι w g =
      GeneralLinearGroup.map (residue (w.adicCompletionIntegers E)) (integralProj E ι w g) :=
  (rfl)

/-- `g ∈ K₀` reduces to `1` at `w` exactly when every entry of `g_w - 1` lies in the maximal ideal
of `𝒪_w`, that is has valuation `< 1`. -/
theorem residueProj_eq_one_iff {w : HeightOneSpectrum (𝓞 E)}
    {g : integralAdelicUnitaryGroup E ι} :
    residueProj E ι w g = 1 ↔
      ∀ i j, Valued.v ((proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
        (1 : Matrix ι ι (w.adicCompletion E)) i j) < 1 := by
  rw [residueProj_apply, ← map_one (GeneralLinearGroup.map (residue (w.adicCompletionIntegers E))),
    GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply]
  -- `𝒪_w` is by definition the valuation subring of the valuation `Valued.v` of `E_w`.
  refine (Valuation.residue_eq_residue_iff_sub_lt_one
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰)).trans ?_
  rw [coe_integralProj_apply, proj_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [one_apply_ne hij]

variable (E ι) in
/-- The **reduction** `K₀ → ∏ᵢ GL_n(k_{wᵢ})` at a family `w` of finite places. -/
def residuePi {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)) :=
  MonoidHom.pi fun i ↦ residueProj E ι (w i)

/-- The component at `i` of the reduction at a family `w` is the reduction at `w i`. -/
@[simp]
theorem residuePi_apply {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) (i : σ) :
    residuePi E ι w g i = residueProj E ι (w i) g :=
  (rfl)

/-! ### Surjectivity of the reduction at split places -/

/-- At a split place `w`, the reduction at `w` of `ι_w(k)` for `k ∈ GL_n(𝒪_w)` is the reduction of
`k`. -/
theorem residueProj_ofSplitPlace_self {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (k : GL ι (w.adicCompletionIntegers E)) :
    residueProj E ι w ⟨_, ofSplitPlace_map_subtype_mem_integralAdelicUnitaryGroup hw k⟩ =
      GeneralLinearGroup.map (residue (w.adicCompletionIntegers E)) k := by
  rw [residueProj_apply, integralProj_eq_iff.2 (proj_ofSplitPlace_self hw _)]

/-- At a split place `w`, `ι_w(k)` reduces to `1` at every place other than `w` and `conj w`. -/
theorem residueProj_ofSplitPlace_of_ne {w u : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (hu : u ≠ w) (hu' : u ≠ w.conjPlace) (k : GL ι (w.adicCompletionIntegers E)) :
    residueProj E ι u ⟨_, ofSplitPlace_map_subtype_mem_integralAdelicUnitaryGroup hw k⟩ = 1 := by
  rw [residueProj_apply, integralProj_eq_iff.2 ((proj_ofSplitPlace_of_ne hw hu hu' _).trans
    (map_one _).symm), map_one]

/-- **Prescribing integral components at places pairwise distinct and non-conjugate.** For any
family `w` of finite places with `wᵢ ≠ wⱼ` for `i ≠ j` and `conj wᵢ ≠ wⱼ` for all `i, j` (so
every `wᵢ` is split), every family of local integral matrices `kᵢ ∈ GL_n(𝒪_{wᵢ})` lifts to an
element `g ∈ K₀` supported on the places `wᵢ` and their conjugates with `g_{wᵢ} = kᵢ`. -/
theorem exists_mem_supportedOn_integralProj_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (k : ∀ i, GL ι ((w i).adicCompletionIntegers E)) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ∧
        ∀ i, integralProj E ι (w i) g = k i := by
  classical
  let f (u : HeightOneSpectrum (𝓞 E)) : GL ι (u.adicCompletionIntegers E) :=
    if h : ∃ i, w i = u then h.choose_spec ▸ k h.choose else 1
  have hf_w (i : σ) : f (w i) = k i := by
    have h1 : ∃ j, w j = w i := ⟨i, rfl⟩
    simp only [f, h1, ↓reduceDIte]
    have htr {j : σ} (h : w j = w i) : h ▸ k j = k i := by
      obtain rfl : j = i := hw h
      rfl
    exact htr h1.choose_spec
  have hf_ne {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, w i ≠ u) : f u = 1 := by
    have h1 : ¬ ∃ i, w i = u := fun ⟨i, hi⟩ ↦ hu i hi
    simp only [f, h1, ↓reduceDIte]
  let y : GL ι 𝔸ᶠ[E] := FiniteAdeleRing.ofLocalIntegralGL E ι f
  have hstar_proj {u : HeightOneSpectrum (𝓞 E)} (hu : ∀ i, (w i).conjPlace ≠ u) :
      GeneralLinearGroup.map (FiniteAdeleRing.proj E u : _ →+* u.adicCompletion E)
        (star y) = 1 := by
    obtain ⟨v, rfl⟩ : ∃ v, u = v.conjPlace := ⟨u.conjPlace, (conjPlace_conjPlace u).symm⟩
    have hv : ∀ i, w i ≠ v := fun i h ↦ hu i (h ▸ rfl)
    rw [← _root_.inv_inj, ← map_inv, FiniteAdeleRing.map_proj_conjPlace_star_inv,
      FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hv, map_one, map_one, map_one, inv_one]
  have hcomm : Commute y (star y) :=
    FiniteAdeleRing.commute_of_forall_map_proj_eq_one_or fun u ↦ by
      by_cases h : ∃ i, w i = u
      · obtain ⟨i, rfl⟩ := h
        exact Or.inr (hstar_proj fun j ↦ hconj j i)
      · exact Or.inl (by
          rw [FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne fun i hi ↦ h ⟨i, hi⟩, map_one])
  refine ⟨ofMulStarInv (FiniteAdeleRing.ofLocalIntegralGL_mem_range_integralGL f) hcomm, ?_,
    fun i ↦ ?_⟩
  · refine mem_supportedOn_iff.2 fun u hu ↦ ?_
    have hw_ne : ∀ i, w i ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    have hwc_ne : ∀ i, (w i).conjPlace ≠ u := fun i h ↦ hu (Set.mem_iUnion.2 ⟨i, by simp [h]⟩)
    rw [proj_eq_map, coe_ofMulStarInv, map_mul, map_inv,
      FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_ne hw_ne, map_one, hstar_proj hwc_ne,
      inv_one, mul_one]
  · rw [integralProj_eq_iff, proj_eq_map, coe_ofMulStarInv, map_mul, map_inv,
      FiniteAdeleRing.map_proj_ofLocalIntegralGL, hf_w i, hstar_proj fun j ↦ hconj j i,
      inv_one, mul_one]

/-- **The reduction at places pairwise distinct and non-conjugate is surjective**, already on the
elements of `K₀` supported on the places `wᵢ` and their conjugates. Here `w` is an arbitrary family
of finite places with `wᵢ ≠ wⱼ` for `i ≠ j` and `conj wᵢ ≠ wⱼ` for all `i, j` (so every `wᵢ` is
split). -/
theorem exists_mem_supportedOn_residuePi_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j)
    (x : ∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E))) :
    ∃ g : integralAdelicUnitaryGroup E ι,
      (g : finiteAdelicUnitaryGroup E ι) ∈
          supportedOn E ι (⋃ i, {w i, (w i).conjPlace}) ∧
        residuePi E ι w g = x := by
  have hlift : ∀ i, ∃ k : GL ι ((w i).adicCompletionIntegers E),
      GeneralLinearGroup.map (residue ((w i).adicCompletionIntegers E)) k = x i := fun i ↦
    GeneralLinearGroup.map_surjective (residue ((w i).adicCompletionIntegers E))
      residue_surjective (x i)
  choose k hk using hlift
  obtain ⟨g, hsupp, hproj⟩ := exists_mem_supportedOn_integralProj_eq hw hconj k
  exact ⟨g, hsupp, funext fun i ↦ by rw [residuePi_apply, residueProj_apply, hproj i, hk i]⟩

/-- **The reduction at places pairwise distinct and non-conjugate is surjective.** -/
theorem residuePi_surjective {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
    (hw : Function.Injective w) (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    Function.Surjective (residuePi E ι w) := fun x ↦
  (exists_mem_supportedOn_residuePi_eq hw hconj x).imp fun _ ↦ And.right

end integralAdelicUnitaryGroup

open integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-! ### The level cut out by a subgroup of the reductions -/

variable (E ι) in
/-- The **level cut out by** a subgroup `H` of `∏ᵢ GL_n(k_{wᵢ})`, for a family `w` of finite places:
the subgroup `K_H = red⁻¹(H)` of `K₀`, read as a subgroup of `G_f`, where `red` is the reduction at
the places `wᵢ`. -/
def residueLevel {σ : Type*} (w : σ → HeightOneSpectrum (𝓞 E))
    (H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  (H.comap (residuePi E ι w)).map (integralAdelicUnitaryGroup E ι).subtype

variable {σ : Type*} {w : σ → HeightOneSpectrum (𝓞 E)}
  {H : Subgroup (∀ i, GL ι (ResidueField ((w i).adicCompletionIntegers E)))}

/-- `g ∈ G_f` lies in `K_H` exactly when `g ∈ K₀` and the reduction of `g` lies in `H`. -/
theorem mem_residueLevel_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ residueLevel E ι w H ↔
      ∃ hg : g ∈ integralAdelicUnitaryGroup E ι, residuePi E ι w ⟨g, hg⟩ ∈ H := by
  simp only [residueLevel, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  exact ⟨fun ⟨k, hk, hkg⟩ ↦ hkg ▸ ⟨k.property, hk⟩, fun ⟨hg, hgH⟩ ↦ ⟨⟨g, hg⟩, hgH, rfl⟩⟩

/-- An element of `K₀` lies in `K_H` exactly when its reduction lies in `H`. -/
@[simp]
theorem coe_mem_residueLevel_iff {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι w H ↔ residuePi E ι w g ∈ H :=
  mem_residueLevel_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨g.property, h⟩⟩

variable (E ι w) in
/-- `K_H` is contained in `K₀`. -/
theorem residueLevel_le_integralAdelicUnitaryGroup (H) :
    residueLevel E ι w H ≤ integralAdelicUnitaryGroup E ι :=
  fun _ hg ↦ (mem_residueLevel_iff.1 hg).1

variable (E ι w) in
/-- `K_H` is monotone in `H`. -/
theorem residueLevel_mono : Monotone (residueLevel E ι w) :=
  fun _ _ hHH' ↦ Subgroup.map_mono (Subgroup.comap_mono hHH')

variable (E ι w) in
/-- The level cut out by the whole product is `K₀`. -/
@[simp]
theorem residueLevel_top : residueLevel E ι w ⊤ = integralAdelicUnitaryGroup E ι := by
  rw [residueLevel, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- **`K_H` contains the elements of `K₀` trivial at every `wᵢ`.** -/
theorem inf_supportedOn_compl_le_residueLevel :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι (Set.range w)ᶜ ≤ residueLevel E ι w H := by
  rintro g ⟨hg, hgS⟩
  refine mem_residueLevel_iff.2 ⟨hg, ?_⟩
  convert H.one_mem
  refine funext fun i ↦ ?_
  rw [residuePi_apply, residueProj_apply, integralProj_eq_iff.2 ((mem_supportedOn_iff.1 hgS (w i)
    (Set.notMem_compl_iff.2 (Set.mem_range_self i))).trans (map_one _).symm), map_one,
    Pi.one_apply]

/-- **`K_H` contains the principal level of every ideal contained in all the `wᵢ`**: an element
congruent to `1` modulo `NÔ` has components congruent to `1` modulo the maximal ideal at every
`wᵢ ⊇ N`. -/
theorem principalUnitaryLevel_le_residueLevel {N : Ideal (𝓞 E)} (hN : ∀ i, N ≤ (w i).asIdeal) :
    principalUnitaryLevel E ι N ≤ residueLevel E ι w H := by
  intro g hg
  have hg₀ := principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hg
  refine mem_residueLevel_iff.2 ⟨hg₀, ?_⟩
  convert H.one_mem
  refine funext fun i ↦ residueProj_eq_one_iff.2 fun a b ↦ ?_
  obtain ⟨h, hgh, hh⟩ := mem_principalUnitaryLevel_iff.1 hg
  have hle := FiniteAdeleRing.valued_le_of_mem_completedIdeal ((hN i).trans (pow_one _).ge)
    (hh a b)
  rw [Nat.cast_one] at hle
  refine lt_one_iff_le_exp_neg_one.2 (Eq.trans_le ?_ hle)
  rw [proj_apply, ← hgh, FiniteAdeleRing.integralGL_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [one_apply_ne hab]

/-- **For a family with finite range, `K_H` is a level**: an open subgroup of `G_f` contained in
`K₀`. -/
theorem isUnitaryLevel_residueLevel (hw : (Set.range w).Finite) :
    IsUnitaryLevel (residueLevel E ι w H) := by
  refine (isUnitaryLevel_principalUnitaryLevel (N := ∏ p ∈ hw.toFinset, p.asIdeal) ?_).mono
    (principalUnitaryLevel_le_residueLevel fun i ↦ Ideal.prod_le_inf.trans
      (Finset.inf_le (hw.mem_toFinset.2 (Set.mem_range_self i))))
    (residueLevel_le_integralAdelicUnitaryGroup E ι w H)
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun p _ ↦ p.ne_bot

/-- **The index of the level cut out by `H`.** For any family of places, pairwise distinct and
pairwise non-conjugate, `[K₀ : K_H] = [∏ᵢ GL_n(k_{wᵢ}) : H]`. -/
theorem relIndex_residueLevel (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) :
    (residueLevel E ι w H).relIndex (integralAdelicUnitaryGroup E ι) = H.index := by
  rw [residueLevel, Subgroup.relIndex, ← Subgroup.comap_subtype,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _),
    Subgroup.index_comap_of_surjective _ (residuePi_surjective hw hconj)]

end TauCeti
