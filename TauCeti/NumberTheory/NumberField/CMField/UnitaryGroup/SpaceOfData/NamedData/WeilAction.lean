/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Haar.PiIntegralAdeles
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place.PiIntegralAdeles

/-!
# The adelic Weil representation on named data

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, let `s` be signs on a finite set `n`, and let `ω_V` be the adelic Weil representation of
`G(s)` on the space of data `𝒮(V)` (`TauCeti.WeilData.dataWeilRep`). Let `S` be a set of finite
places disjoint from its conjugate, `B_S` the box of the vectors integral at every place of `S`,
and `Ψ·f` the vector of `𝒮(V)` named by a Schwartz–Bruhat function `Ψ` above `S`
(`TauCeti.WeilData.schrodingerOp`).

For `g ∈ G(s)` with finite component `g_f`, the vector `u = ω_V(g)((1_{B_S} ∘ g_f)·f)` is fixed by
the vacuum projection `P^S`, and

`ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`.

If `g ∈ G_f` is `1` outside `S ∪ conj S`, then `u` is a multiple of `P^S f` and

`ω_V(g)(Ψ·f) = conj χ_𝔸(det_S g) · (Ψ ∘ g⁻¹)·f`,

where `χ_𝔸` is the adelic character of the Weil data and `det_S g` is the determinant of the
matrix equal to `g` at the places of `S` and to `1` elsewhere. In the Schrödinger model of the
places of `S ∪ conj S`, this is the action of `g` by `Ψ ↦ Ψ ∘ g⁻¹` twisted by a character of the
determinant.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.IsSchwartzBruhatAbove.comp_smul`: `x ↦ Ψ(g x)` is
  Schwartz–Bruhat above `S` for `g ∈ GL_n(𝔸_f)`.
* `TauCeti.WeilData.localInner_indicator_integralBox_comp_smul`: the local inner product of
  `1_{B_S}` with `x ↦ 1_{B_S}(g x)` is `|Δ_f(g_S)|⁻²`, with `g_S` the cut of `g` along `S`, and
  `TauCeti.WeilData.projOn_schrodingerOp_indicator_comp`: `P^S((1_{B_S} ∘ g)·f)` is that number
  times `P^S f`.
* `TauCeti.WeilData.dataWeilRep_schrodingerOp_schrodingerAct_comp`: `ω_V(g)` moves the translate
  `ρ(y)` of a name to `ϱ(finVec(e_{S ∪ conj S} y))`, and
  `TauCeti.WeilData.dataWeilRep_schrodingerOp_schrodingerCombination_comp`: its action on
  combinations of translates of the box.
* `TauCeti.WeilData.projOn_dataWeilRep_schrodingerOp_comp`: `P^S u = u`.
* `TauCeti.WeilData.dataWeilRep_schrodingerOp`: `ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_schrodingerOp`: the law for `g ∈ G_f` equal to `1`
  outside `S ∪ conj S`.

## Attribution

Ported from `New.Space.omega_schrodingerOp` and
`New.Space.omega_schrodingerOp_of_mem_supportedOn` (with the private map
`New.Space.omegaSchrodingerMap` and its lemma) and `New.Space.localInner_boxIndicator_mulVec` in
`src/Lib/Weil/MixedModel/NamedData.lean`, and from `New.IsSchwartzBruhat.comp_mulVec` in
`src/Lib/Weil/MixedModel/SchwartzBruhat.lean`, of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix Matrix.GeneralLinearGroup Function TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set (HeightOneSpectrum R)}
  {f : (ι → FiniteAdeleRing R K) → ℂ}

/-- The composite `x ↦ f(g x)` of a Schwartz–Bruhat function above `S` with an invertible matrix
`g` over the finite adeles is Schwartz–Bruhat above `S`. -/
theorem IsSchwartzBruhatAbove.comp_smul (hf : IsSchwartzBruhatAbove S f)
    (g : GL ι (FiniteAdeleRing R K)) :
    IsSchwartzBruhatAbove S fun x ↦ f (g • x) := by
  -- `g` commutes with the projection onto `S`, which is a scalar.
  have hproj (x : ι → FiniteAdeleRing R K) : projectPlaces S (g • x) = g • projectPlaces S x := by
    rw [projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  refine isSchwartzBruhatAbove_iff.2 ⟨hf.isLocallyConstant.comp_continuous
    (continuous_const_smul g), fun x ↦ by rw [← hproj, hf.project_eq],
    (g⁻¹ • ·) '' (projectPlaces S '' support f),
    hf.isCompact_image_support.image (continuous_const_smul _), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨projectPlaces S (g • x), ⟨g • x, hx, rfl⟩, by
    rw [hproj]
    exact inv_smul_smul g _⟩

/-- **Integrality of a transformed vector at `S`.** For an integral vector `x` and
`g ∈ GL_n(𝔸_f)`, `g x` is integral at every place of `S` exactly when `g_S x` is integral, where
`g_S` is `g` at the places of `S` and `1` elsewhere. -/
theorem smul_mem_integralBox_iff_cutGL_smul_mem
    {S : Set (HeightOneSpectrum R)} (g : GL ι (FiniteAdeleRing R K)) {x : ι → FiniteAdeleRing R K}
    (hx : x ∈ piIntegralAdeles R K ι) :
    g • x ∈ integralBox S ↔ (isIdempotentElem_indicatorOne (K := K) S).cutGL g • x ∈
      piIntegralAdeles R K ι := by
  set he := isIdempotentElem_indicatorOne (K := K) S
  -- `g_S` agrees with `g` at the places of `S` and with `1` off `S`.
  have hS : projectPlaces S (he.cutGL g • x) = projectPlaces S (g • x) := by
    simp only [projectPlaces_eq_smul, Units.smul_def, Matrix.smul_eq_mulVec, ← mulVec_smul,
      he.val_cutGL_mulVec_smul]
  have hSc : projectPlaces Sᶜ (he.cutGL g • x) = projectPlaces Sᶜ x := by
    simp only [projectPlaces_eq_smul, ← one_sub_indicatorOne, Units.smul_def,
      Matrix.smul_eq_mulVec, ← mulVec_smul, he.val_cutGL_mulVec_one_sub_smul]
  have hmem {y : ι → FiniteAdeleRing R K} :
      y ∈ piIntegralAdeles R K ι ↔ y ∈ integralBox S ∧ y ∈ integralBox Sᶜ := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox_compl S, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [hmem, mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (he.cutGL g • x),
    mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ (he.cutGL g • x), hS, hSc,
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles S (g • x),
    ← mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles Sᶜ x]
  exact (and_iff_left (hmem.1 hx).2).symm

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {S : Set (HeightOneSpectrum (𝓞 E))}

local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-- **The box against its transform.** For `g ∈ GL_n(𝔸_f)`, the local inner product above `S` of
the indicator of the box `B_S` with `x ↦ 1_{B_S}(g x)` is `|Δ_f(g_S)|⁻²`, where `g_S` is `g` at
the places of `S` and `1` elsewhere. -/
theorem localInner_indicator_integralBox_comp_smul (g : GL n 𝔸ᶠ[E]) :
    localInner S (finiteVectorMeasure (𝓞 E) E n)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
        (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (g • x)) =
      ((‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL g)‖ ^ 2)⁻¹ : ℝ) := by
  classical
  set he := isIdempotentElem_indicatorOne (K := E) S
  set h := he.cutGL g
  set μ := finiteVectorMeasure (𝓞 E) E n
  -- the integral vectors `x` with `h x` integral
  set H : AddSubgroup (n → 𝔸ᶠ[E]) :=
    Ôⁿ.comap (h : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom ⊓ Ôⁿ
  have hBopen : IsOpen (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) :=
    (integralBox S).isOpen
  have hOpen : IsOpen (Ôⁿ : Set (n → 𝔸ᶠ[E])) := isOpen_piIntegralAdeles (𝓞 E) E n
  have hset : (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])) ∩
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])) ∩
        (g • ·) ⁻¹' (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E]))) = H := by
    rw [← Set.inter_assoc, Set.inter_comm (integralBox (K := E) (ι := n) Sᶜ : Set (n → 𝔸ᶠ[E])),
      coe_integralBox_inter_coe_integralBox_compl]
    ext x
    -- on `Ôⁿ`, `g x ∈ B_S` exactly when `h x` is integral
    exact ⟨fun ⟨hx, hg⟩ ↦ ⟨(smul_mem_integralBox_iff_cutGL_smul_mem g hx).1 hg, hx⟩,
      fun ⟨hh, hx⟩ ↦ ⟨hx, (smul_mem_integralBox_iff_cutGL_smul_mem g hx).2 hh⟩⟩
  -- `[Ôⁿ : H] = |Δ_f(h)|²`, which is not zero
  have hindex : (H.relIndex Ôⁿ : ℝ) = ‖W.finMultiplier h‖ ^ 2 := by
    rw [AddSubgroup.inf_relIndex_right, W.norm_finMultiplier_sq]
  have hne : H.relIndex Ôⁿ ≠ 0 := by
    have := pow_ne_zero 2 (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero h))
    rw [← hindex] at this
    exact_mod_cast this
  have : H.IsFiniteRelIndex Ôⁿ := ⟨hne⟩
  have hmeas := AddSubgroup.relIndex_mul_measure_of_le (H := H) (K := Ôⁿ) inf_le_right
    hOpen.measurableSet ((hOpen.preimage (continuous_const_smul h)).inter hOpen).measurableSet μ
  rw [finiteVectorMeasure_piIntegralAdeles, mul_comm] at hmeas
  have hcomp : (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator
      (fun _ ↦ (1 : ℂ)) (g • x)) =
        ((g • ·) ⁻¹' (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E]))).indicator fun _ ↦ 1 :=
    funext fun x ↦ (Set.indicator_comp_right (g • ·) (g := fun _ ↦ (1 : ℂ))).symm
  rw [hcomp, localInner_indicator_indicator S μ
    (hBopen.measurableSet.inter (hBopen.preimage (continuous_const_smul g)).measurableSet
      |>.nullMeasurableSet), hset, Measure.real, ← hindex,
    ENNReal.eq_inv_of_mul_eq_one_left hmeas, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- **The vacuum projection of the box transported by `g`.** Let `S` be disjoint from its
conjugate and `g ∈ GL_n(𝔸_f)`. Then `P^S((1_{B_S} ∘ g)·f) = ⟨1_{B_S}, 1_{B_S} ∘ g⟩_S · P^S f`. -/
theorem projOn_schrodingerOp_indicator_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (g : GL n 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.projOn s S (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (g • x), W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul g)⟩ f) =
      localInner S (finiteVectorMeasure (𝓞 E) E n)
          ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
          (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
            (g • x)) •
        W.projOn s S f := by
  have hB : IsSchwartzBruhatAbove S
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  set v := W.schrodingerOp s hc
    ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) (g • x),
      W.mem_range_schrodingerCombination hc (hB.comp_smul g)⟩ f with hv
  set c := localInner S (finiteVectorMeasure (𝓞 E) E n)
    ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
    (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) (g • x))
  -- `v - c · P^S f` is orthogonal to the image of `P^S`, which is named by the box.
  have hpair (w : W.spaceOfData s) :
      ReproducingModel.innerSL (W.projOn s S w) (v - c • W.projOn s S f) = 0 := by
    have h := W.innerSL_schrodingerOp hc hB (hB.comp_smul g) w f
    rw [W.schrodingerOp_indicator] at h
    rw [map_sub, map_smul, hv, h, smul_eq_mul, sub_self]
  have hx : W.projOn s S v - c • W.projOn s S f = W.projOn s S (v - c • W.projOn s S f) := by
    rw [map_sub, map_smul, W.projOn_projOn_apply]
  refine sub_eq_zero.1 (ReproducingModel.eq_zero_of_innerSL_self ?_)
  rw [hx, ← innerSL_projOn, W.projOn_projOn_apply, hpair]

/-! ### The Weil action on named data -/

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- **Transport of translates.** Let `S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat above
`S`, and `g ∈ G(s)` with finite component `g_f`. Then
`ω_V(g)((ρ(y)Ψ ∘ g_f)·f) = ϱ(finVec(e_{S ∪ conj S} y)) ω_V(g)((Ψ ∘ g_f)·f)`. -/
theorem dataWeilRep_schrodingerOp_schrodingerAct_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (g : adelicUnitaryGroup E s)
    (y : n → 𝔸ᶠ[E]) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ W.schrodingerAct (indicatorOne S) y Ψ (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hΨ y).comp_smul _)⟩ f) =
      W.dataHeisenbergRep s (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y))
        (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
          ⟨fun x ↦ Ψ (adelicUnitaryGroup.finitePart E s g • x),
            W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f)) := by
  classical
  set k := adelicUnitaryGroup.finitePart E s g
  obtain ⟨z, rfl⟩ : ∃ z, k • z = y := ⟨k⁻¹ • y, smul_inv_smul k y⟩
  -- `k` keeps the hermitian pairing, so `ρ(k z)Ψ ∘ k = ρ(z)(Ψ ∘ k)`.
  have hfun : (fun x ↦ W.schrodingerAct (indicatorOne S) (k • z) Ψ (k • x)) =
      W.schrodingerAct (indicatorOne S) z fun x ↦ Ψ (k • x) := by
    funext x
    have hk := star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup
      (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp k.property) z (2 • x + z)
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] at hk ⊢
    rw [schrodingerAct_apply, schrodingerAct_apply, ← hk, mulVec_add, mulVec_smul, mulVec_add]
  -- `k` commutes with the projection onto the places of `S ∪ conj S`.
  have hvec : g • W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) z) =
      W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (k • z)) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero,
      projectPlaces_eq_smul, projectPlaces_eq_smul, smul_comm]
  simp only [hfun]
  rw [← hvec, ← dataWeilRep_dataHeisenbergRep]
  exact congrArg (W.dataWeilRep s h₄ h₇ g)
    (W.dataHeisenbergRep_schrodingerOp hc (hΨ.comp_smul (k : GL n 𝔸ᶠ[E])) z f).symm

/-- **The box transported by `g` is fixed by `P^S`.** Let `S` be disjoint from its conjugate and
`g ∈ G(s)` with finite component `g_f`. Then `u = ω_V(g)((1_{B_S} ∘ g_f)·f)` satisfies
`P^S u = u`. -/
theorem projOn_dataWeilRep_schrodingerOp_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) =
      W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f) := by
  set e := indicatorOne (K := E) S
  set k := adelicUnitaryGroup.finitePart E s g
  set B := (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)
  have hB : IsSchwartzBruhatAbove S B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  refine W.map_projOn_eq_const (ContinuousLinearMap.id ℂ _) fun y hy ↦ ?_
  -- The integral translates, corrected by the semicharacter, fix the box.
  have hT : projectPlaces (S ∪ conjPlace ⁻¹' S) y = (e + star e) • y :=
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc y
  set a : ℂ := ↑(W.semichar ((e + star e) • y))
  have hy' : (e + star e) • y ∈ Ôⁿ := by
    rw [← hT]
    exact projectPlaces_mem_piIntegralAdeles _ hy
  have hfix : a • W.schrodingerAct e y B = B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.semichar_smul_schrodingerAct_indicator_integralBox hc fun i ↦ mem_piIntegralAdeles.1 hy' i
  have hrange : (⟨fun x ↦ B (k • x), W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        a • ⟨fun x ↦ W.schrodingerAct e y B (k • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hB y).comp_smul _)⟩ :=
    Subtype.ext (funext fun x ↦ (congrFun hfix (k • x)).symm)
  rw [ContinuousLinearMap.id_apply, finHeisenbergOp_apply,
    ← W.dataWeilRep_schrodingerOp_schrodingerAct_comp h₄ h₇ hc hB, hT, hrange, map_smul,
    smul_apply, map_smul]

/-- **The Weil action on combinations of translates.** Let `S` be disjoint from its conjugate and
`g ∈ G(s)` with finite component `g_f`, and put `u = ω_V(g)((1_{B_S} ∘ g_f)·f)`. For coefficients
`c` with `Ψ = Σ_y c_y ρ(y) 1_{B_S}`,
`ω_V(g)((Ψ ∘ g_f)·f) = Σ_y c_y ϱ(finVec(e_{S ∪ conj S} y)) P^S u`. -/
theorem dataWeilRep_schrodingerOp_schrodingerCombination_comp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s) (c : (n → 𝔸ᶠ[E]) →₀ ℂ) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ W.schrodingerCombination S c (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ f) =
      W.heisenbergCombination s S c (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
        ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
          (adelicUnitaryGroup.finitePart E s g • x),
          W.mem_range_schrodingerCombination hc
            ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) := by
  set k := adelicUnitaryGroup.finitePart E s g
  set B := (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)
  have hB : IsSchwartzBruhatAbove S B := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox S
  set u := W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
    ⟨fun x ↦ B (k • x), W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f)
  have hu : W.projOn s S u = u := W.projOn_dataWeilRep_schrodingerOp_comp h₄ h₇ hc g f
  -- Both sides are linear in `c`, and agree on a single translate by
  -- `dataWeilRep_schrodingerOp_schrodingerAct_comp`.
  induction c using Finsupp.induction_linear with
  | zero =>
    have h0 : (⟨fun x ↦ W.schrodingerCombination S 0 (k • x),
        W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S 0).comp_smul _)⟩ :
        LinearMap.range (W.schrodingerCombination (n := n) S)) = 0 :=
      Subtype.ext (funext fun x ↦ by simp)
    rw [h0, map_zero, _root_.zero_apply, map_zero, map_zero, _root_.zero_apply]
  | add c d hc' hd =>
    have hadd : (⟨fun x ↦ W.schrodingerCombination S (c + d) (k • x),
        W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S (c + d)).comp_smul _)⟩ :
        LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨fun x ↦ W.schrodingerCombination S c (k • x), W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ +
        ⟨fun x ↦ W.schrodingerCombination S d (k • x), W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S d).comp_smul _)⟩ :=
      Subtype.ext (funext fun x ↦ by simp)
    rw [hadd, map_add, _root_.add_apply, map_add, hc', hd, map_add, _root_.add_apply]
  | single y a =>
    have hsingle : (⟨fun x ↦ W.schrodingerCombination S (Finsupp.single y a) (k • x),
        W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S _).comp_smul _)⟩ :
        LinearMap.range (W.schrodingerCombination (n := n) S)) =
        a • ⟨fun x ↦ W.schrodingerAct (indicatorOne S) y B (k • x),
          W.mem_range_schrodingerCombination hc
            ((W.isSchwartzBruhatAbove_schrodingerAct hB y).comp_smul _)⟩ :=
      Subtype.ext (funext fun x ↦ by simp [schrodingerCombination_single, B])
    rw [hsingle, map_smul, smul_apply, map_smul,
      W.dataWeilRep_schrodingerOp_schrodingerAct_comp h₄ h₇ hc hB,
      heisenbergCombination_single_apply, hu]

/-- **The Weil action on named data.** Let `S` be disjoint from its conjugate, `Ψ` Schwartz–Bruhat
above `S`, and `g ∈ G(s)` with finite component `g_f`. With `u = ω_V(g)((1_{B_S} ∘ g_f)·f)`, which
is fixed by `P^S`, `ω_V(g)(Ψ·f) = (Ψ ∘ g_f⁻¹)·u`. -/
theorem dataWeilRep_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (g : adelicUnitaryGroup E s)
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      W.schrodingerOp s hc
        ⟨fun x ↦ Ψ ((adelicUnitaryGroup.finitePart E s g)⁻¹ • x),
          W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩
        (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc
          ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
            (adelicUnitaryGroup.finitePart E s g • x),
            W.mem_range_schrodingerCombination hc
              ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f)) := by
  set k := adelicUnitaryGroup.finitePart E s g
  obtain ⟨c, hc'⟩ := W.mem_range_schrodingerCombination hc (hΨ.comp_smul (k⁻¹ : GL n 𝔸ᶠ[E]))
  have hΨc : (⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨fun x ↦ W.schrodingerCombination S c (k • x), W.mem_range_schrodingerCombination hc
          ((W.isSchwartzBruhatAbove_schrodingerCombination S c).comp_smul _)⟩ :=
    Subtype.ext (funext fun x ↦ by
      -- evaluate both elements of the range at `x`
      change Ψ x = W.schrodingerCombination S c (k • x)
      rw [hc']
      exact congrArg Ψ (inv_smul_smul (k : GL n 𝔸ᶠ[E]) x).symm)
  have hΨc' : (⟨fun x ↦ Ψ (k⁻¹ • x), W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ :
      LinearMap.range (W.schrodingerCombination (n := n) S)) =
        ⟨W.schrodingerCombination S c, LinearMap.mem_range_self _ c⟩ :=
    Subtype.ext (funext fun x ↦ by
      -- evaluate both elements of the range at `x`
      change Ψ (k⁻¹ • x) = W.schrodingerCombination S c x
      -- `hc'` is stated with `(k : GL n 𝔸_f)⁻¹ = ↑(k⁻¹)`
      rw [hc']
      rfl)
  rw [hΨc, W.dataWeilRep_schrodingerOp_schrodingerCombination_comp h₄ h₇ hc, hΨc',
    schrodingerOp_schrodingerCombination]

/-- **The Weil action of finite points supported on `S ∪ conj S`.** Let `S` be disjoint from its
conjugate, `Ψ` Schwartz–Bruhat above `S`, and `g ∈ G_f` equal to `1` outside `S ∪ conj S`. Then
`ω_V(g)(Ψ·f) = conj χ_𝔸(det g_S) · (Ψ ∘ g⁻¹)·f`, where `χ_𝔸` is the adelic character of the Weil
data and `g_S` is `g` at the places of `S` and `1` elsewhere. -/
theorem dataWeilRep_ofFinite_schrodingerOp
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)
        (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f) =
      conj (W.adelicChar.finitePart
          (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) •
        W.schrodingerOp s hc
          ⟨fun x ↦ Ψ (g⁻¹ • x), W.mem_range_schrodingerCombination hc (hΨ.comp_smul _)⟩ f := by
  -- `v = (1_{B_S} ∘ g)·f`, and `ω_V(g) v` is fixed by `P^S`.
  obtain ⟨v, hv⟩ : ∃ v, v = W.schrodingerOp s hc
      ⟨fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
        (adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) • x),
        W.mem_range_schrodingerCombination hc
          ((isSchwartzBruhatAbove_integralBox S).comp_smul _)⟩ f := ⟨_, rfl⟩
  have hfix : W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v) =
      W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v := by
    rw [hv]
    exact W.projOn_dataWeilRep_schrodingerOp_comp h₄ h₇ hc _ f
  -- `P^S v = c · P^S f` with `c = ⟨1_{B_S}, 1_{B_S} ∘ g⟩_S`.
  set c := localInner S (finiteVectorMeasure (𝓞 E) E n)
    ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
    (fun x ↦ (integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1)
      ((g : GL n 𝔸ᶠ[E]) • x)) with hc_def
  have hproj : W.projOn s S v = c • W.projOn s S f := by
    rw [hv]
    simp only [adelicUnitaryGroup.finitePart_ofFinite]
    -- `g • x` for `g` in the subgroup `G_f` is `(g : GL n 𝔸_f) • x`
    exact W.projOn_schrodingerOp_indicator_comp hc (g : GL n 𝔸ᶠ[E]) f
  -- `ω_V(g) v = Δ_f(g) · P^S v`, from the compression of `ω_V(g⁻¹)` to the image of `P^S`.
  have hω : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) • W.projOn s S v := by
    have h := W.projOn_dataWeilRep_ofFinite h₄ h₇ (inv_mem hg) hfix
    have hinv : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) v) = v := by
      simpa only [map_inv, inv_inv] using
        W.dataWeilRep_dataWeilRep_inv h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)⁻¹ v
    rw [hinv, Subgroup.coe_inv, finMultiplier_coe_inv, Complex.conj_conj] at h
    rw [h, smul_inv_smul₀ (W.finMultiplier_ne_zero _)]
  -- `Δ_f(g) c = conj χ_𝔸(det g_S)`.
  have hmult : W.finMultiplier (g : GL n 𝔸ᶠ[E]) * c =
      conj (W.adelicChar.finitePart
        (det ((isIdempotentElem_indicatorOne S).cutGL (g : GL n 𝔸ᶠ[E]))) : ℂ) := by
    have hne : (‖W.finMultiplier ((isIdempotentElem_indicatorOne S).cutGL
        (g : GL n 𝔸ᶠ[E]))‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (W.finMultiplier_ne_zero _))
    rw [hc_def, W.localInner_indicator_integralBox_comp_smul,
      W.finMultiplier_eq_of_mem_supportedOn (Set.disjoint_left.2 fun v hv hcv ↦
        indicatorOne_mul_star_eq_zero_iff.1 hc v hv hcv) hg]
    push_cast
    field_simp
  rw [W.dataWeilRep_schrodingerOp h₄ h₇ hc hΨ, ← hv, hω, hproj, smul_smul, hmult, map_smul,
    schrodingerOp_projOn]
  simp only [adelicUnitaryGroup.finitePart_ofFinite]

end TauCeti.WeilData
