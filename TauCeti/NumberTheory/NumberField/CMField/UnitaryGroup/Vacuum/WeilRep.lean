/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.MeasureTheory.Group.OpenSubgroup.FiniteQuotient
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox

/-!
# The adelic Weil representation on the vacuum projections and the finite part

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root
of unity, let `s` be signs on a finite set `n`, and let `ω_V` be the adelic Weil representation of
`G(s)` on the space of data `𝒮(V)` (`TauCeti.WeilData.dataWeilRep`). Write `ϱ_f` for the finite
Heisenberg operators, `vac` for the vacuum, `P^S` for the vacuum projection above a set `S` of
finite places (`TauCeti.WeilData.projOn`), `pr_∞` for the real projection, `𝒮_f(V)` for the
finite part, `Δ_f` for the finite multiplier, `Ôⁿ` for the integral vectors and `K₀` for the
integral subgroup of the finite unitary group `G_f`. An element `g ∈ G_f` acts as `(1, g) ∈ G(s)`.

`ω_V(g)` moves the finite Heisenberg operators: `ω_V(g) ϱ_f(z) = ϱ_f(g_f z) ω_V(g)`. If `g_w` is
integral at every place `w ∈ S`, then `g_f` permutes the integral vectors above `S ∪ conj S`
averaged by `P^S`, so `ω_V(g)` commutes with `P^S`. If `g ∈ G_f` is `1` outside `S ∪ conj S`,
it acts on the image of `P^S` through the vacuum, by the scalar `(conj Δ_f(g))⁻¹ = Δ_f(g⁻¹)⁻¹`,
and trivially if moreover `g ∈ K₀`.

Averaging over `y ∈ Ôⁿ` gives `ω_V(g) vac = Δ_f(g) · ∫_{Ôⁿ} ϱ_f(g y) vac`, and the integrand only
depends on the class of `y` modulo `Ôⁿ ∩ g⁻¹Ôⁿ`, so
`ω_V(g) vac = (Δ_f(g) / |Δ_f(g)|²) · Σ_q ϱ_f(g y_q) vac` over representatives `y_q` of
`Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`. Hence `𝒮_f(V)` is stable under `G_f`, its vectors are fixed by a
neighbourhood of `1` in `G_f`, and a vector of `𝒮_f(V)` fixed by every `ϱ_f(g y)`, `y ∈ Ôⁿ`, is a
multiple of `ω_V(g) vac`.

## Main results

* `TauCeti.WeilData.dataWeilRep_finHeisenbergOp`: `ω_V(g) ϱ_f(z) = ϱ_f(g_f z) ω_V(g)`.
* `TauCeti.WeilData.dataWeilRep_projOn`: `ω_V(g) P^S = P^S ω_V(g)` if `g_w ∈ GL_n(𝒪_w)` for
  every `w ∈ S`.
* `TauCeti.WeilData.projOn_dataWeilRep_ofFinite`: if `g ∈ G_f` is `1` outside `S ∪ conj S` and
  `P^S f = f`, then `P^S ω_V(g) f = (conj Δ_f(g))⁻¹ · f`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_eq_self`: if moreover `g ∈ K₀`, then `ω_V(g) f = f`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_dataVacuum_eq_finsum`: `ω_V(g) vac` as a sum over
  `Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`.
* `TauCeti.WeilData.dataWeilRep_ofFinite_mem_finitePart`,
  `TauCeti.WeilData.eventually_dataWeilRep_ofFinite_eq_self`,
  `TauCeti.WeilData.exists_eq_smul_dataWeilRep_ofFinite_dataVacuum`: `𝒮_f(V)` is stable under
  `G_f`, its vectors are smooth, and the vectors fixed by `ϱ_f(g Ôⁿ)` are multiples of
  `ω_V(g) vac`.

## Attribution

Ported from `New.Space.omega_projOn`, `New.Space.projOn_omega`,
`New.Space.omega_eq_self_of_mem_stdLevel`, `New.Space.omega_vacElem_sum`,
`New.Space.omega_mem_finitePart`, `New.Space.exists_eq_smul_omega_vacElem` and
`New.Space.eventually_omega_eq_self`, with their auxiliary lemmas, in
`src/Lib/Weil/Construction/VacuumProjections.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `ω` integral at `S` commutes with `P^S`
through the component of `g` on `S ∪ conj S`; here through the cut of `g_f` along `S ∪ conj S`
(`TauCeti.finiteAdelicUnitaryGroup.cut`), and the sum over the cosets is computed with
`MeasureTheory.card_smul_setIntegral_eq_measureReal_smul_sum`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField MeasureTheory Matrix Filter Topology
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

local notation3 "Ôⁿ" => piIntegralAdeles (𝓞 E) E n

/-! ### The vacuum projections and the real insertion -/

/-- The vacuum projection depends only on `S ∪ conj S`. -/
theorem projOn_congr {S S' : Set (HeightOneSpectrum (𝓞 E))}
    (h : S ∪ conjPlace ⁻¹' S = S' ∪ conjPlace ⁻¹' S') : W.projOn s S = W.projOn s S' :=
  ContinuousLinearMap.ext fun f ↦ by rw [projOn_apply, projOn_apply, h]

/-- The vacuum projection commutes with the real insertion: `P^S (v ⊗ f) = v ⊗ P^S f`. -/
theorem projOn_realIntegrated [DecidableEq (InfinitePlace E)] (S : Set (HeightOneSpectrum (𝓞 E)))
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.projOn s S (W.realIntegrated s v f) = W.realIntegrated s v (W.projOn s S f) := by
  rw [W.map_projOn (W.realIntegrated s v), projOn_apply]
  exact setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun y _ ↦
    (W.realIntegrated_finHeisenbergOp s v _ f).symm

/-- The vacuum projection commutes with the real projection: `pr_∞ (P^S f) = P^S (pr_∞ f)`. -/
theorem projReal_projOn (S : Set (HeightOneSpectrum (𝓞 E))) (f : W.spaceOfData s) :
    W.projReal s (W.projOn s S f) = W.projOn s S (W.projReal s f) := by
  classical
  rw [projReal_apply, projReal_apply, projOn_realIntegrated]

/-- The vacuum projection `P^S` commutes with the finite Heisenberg operator of a vector `y` that
vanishes at every place of `S ∪ conj S`. -/
theorem projOn_finHeisenbergOp_of_projectPlaces_eq_zero {S : Set (HeightOneSpectrum (𝓞 E))}
    {y : n → 𝔸ᶠ[E]} (hy : projectPlaces (S ∪ conjPlace ⁻¹' S) y = 0) (f : W.spaceOfData s) :
    W.projOn s S (W.finHeisenbergOp s y f) = W.finHeisenbergOp s y (W.projOn s S f) := by
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smul,
    W.projOn_dataHeisenbergRep_finVec hy]

/-! ### `ω_V` and the vacuum projections -/

/-- Every element of `G_f` is supported on all finite places. -/
theorem _root_.TauCeti.finiteAdelicUnitaryGroup.mem_supportedOn_univ
    (g : finiteAdelicUnitaryGroup E n) : g ∈ finiteAdelicUnitaryGroup.supportedOn E n Set.univ :=
  finiteAdelicUnitaryGroup.mem_supportedOn_iff.2 fun w hw ↦ (hw (Set.mem_univ w)).elim

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include h₄ h₇

/-- **`ω_V` moves the finite Heisenberg operators**: `ω_V(g) ϱ_f(z) f = ϱ_f(g_f z) ω_V(g) f`. -/
theorem dataWeilRep_finHeisenbergOp (g : adelicUnitaryGroup E s) (z : n → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.finHeisenbergOp s z f) =
      W.finHeisenbergOp s (adelicUnitaryGroup.finitePart E s g • z)
        (W.dataWeilRep s h₄ h₇ g f) := by
  classical
  have h : g • W.finVec z = W.finVec (adelicUnitaryGroup.finitePart E s g • z) := by
    rw [finVec_eq_coordEquiv, finVec_eq_coordEquiv, smul_coordEquiv, smul_zero]
  rw [finHeisenbergOp_apply, finHeisenbergOp_apply, map_smul, dataWeilRep_dataHeisenbergRep, h,
    semichar_unitary_smul]

/-- An element of `G_f` acts on the real insertion through the second factor:
`ω_V(g) (v ⊗ f) = v ⊗ ω_V(g) f` for `g ∈ G_f`. -/
theorem dataWeilRep_ofFinite_realIntegrated [DecidableEq (InfinitePlace E)]
    (g : finiteAdelicUnitaryGroup E n)
    (v : ReproducingModel (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n)) (Fock.gaussian (InfinitePlace E × n)))
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.realIntegrated s v f) =
      W.realIntegrated s v (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) := by
  rw [dataWeilRep_realIntegrated, adelicUnitaryGroup.infinitePart_ofFinite,
    adelicUnitaryGroup.finitePart_ofFinite, map_one, map_one, one_apply_eq_self]

/-- **`ω_V` commutes with the vacuum projections at integral places**: if `g_w ∈ GL_n(𝒪_w)` for
every `w ∈ S`, then `ω_V(g) P^S = P^S ω_V(g)`. -/
theorem dataWeilRep_projOn {S : Set (HeightOneSpectrum (𝓞 E))} {g : adelicUnitaryGroup E s}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n S)
    (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.projOn s S f) = W.projOn s S (W.dataWeilRep s h₄ h₇ g f) := by
  set T := S ∪ conjPlace ⁻¹' S with hTdef
  have hT : conjPlace ⁻¹' T = T := by
    ext w
    simp only [T, Set.preimage_union, Set.mem_union, Set.mem_preimage, conjPlace_conjPlace]
    tauto
  -- on the vectors above `T`, `g_f` acts as its cut `k` along `T`, which lies in `K₀`
  set k := finiteAdelicUnitaryGroup.cut E n T hT (adelicUnitaryGroup.finitePart E s g)
  have hk : k ∈ integralAdelicUnitaryGroup E n :=
    (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_mem_integralOn hT).2
      (by rwa [finiteAdelicUnitaryGroup.integralOn_union_preimage_conjPlace])
  have he := isIdempotentElem_indicatorOne (K := E) T
  have hmove (y : n → 𝔸ᶠ[E]) :
      adelicUnitaryGroup.finitePart E s g • projectPlaces T y = projectPlaces T (k • y) := by
    simp only [projectPlaces_eq_smul, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, k,
      finiteAdelicUnitaryGroup.val_cut, add_mulVec, smul_mulVec, mulVec_smul, one_mulVec, smul_add,
      smul_smul, he.eq, mul_sub, mul_one, sub_self, zero_smul, add_zero]
  -- `k` preserves `Ôⁿ` and the measure
  have hpre : (k • · : (n → 𝔸ᶠ[E]) → n → 𝔸ᶠ[E]) ⁻¹' (Ôⁿ : Set (n → 𝔸ᶠ[E])) = Ôⁿ :=
    Set.ext fun y ↦ SetLike.ext_iff.1 (comap_piIntegralAdeles_eq_of_mem_range_integralGL
      (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hk)) y
  have hmp := finiteAdelicUnitaryGroup.measurePreserving_smul k (finiteVectorMeasure (𝓞 E) E n)
  rw [W.map_projOn (W.dataWeilRep s h₄ h₇ g), projOn_apply, ← hTdef]
  simp_rw [dataWeilRep_finHeisenbergOp, hmove]
  -- `y ↦ k y` is a homeomorphism, with inverse `y ↦ k⁻¹ y`
  have hcont (h : finiteAdelicUnitaryGroup E n) : Continuous (h • · : (n → 𝔸ᶠ[E]) → n → 𝔸ᶠ[E]) := by
    simpa only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] using
      continuous_const.matrix_mulVec continuous_id'
  let e : (n → 𝔸ᶠ[E]) ≃ₜ (n → 𝔸ᶠ[E]) :=
    { toEquiv := MulAction.toPerm k, continuous_toFun := hcont k, continuous_invFun := hcont k⁻¹ }
  conv_lhs => rw [← hpre]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun y ↦ W.finHeisenbergOp s (projectPlaces T y) (W.dataWeilRep s h₄ h₇ g f)) _

/-- If `g ∈ G_f` is `1` outside `S ∪ conj S`, then `P^S ω_V(g) vac = (conj Δ_f(g))⁻¹ · vac`. -/
theorem projOn_dataWeilRep_ofFinite_dataVacuum {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S)) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
      (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹ • W.dataVacuum s := by
  classical
  set T := S ∪ conjPlace ⁻¹' S
  -- `g` is integral off `T`, so `P^{Tᶜ}` fixes `u`
  have hcompl : W.projOn s Tᶜ
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) =
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) := by
    rw [← dataWeilRep_projOn, projOn_dataVacuum]
    refine finiteAdelicUnitaryGroup.mem_integralOn_iff.2 fun w hw ↦ ?_
    rw [adelicUnitaryGroup.finitePart_ofFinite,
      finiteAdelicUnitaryGroup.mem_supportedOn_iff.1 hg w hw]
    exact one_mem _
  -- `g` commutes with `pr_∞`, which fixes the vacuum
  have hreal : W.projReal s (W.projOn s S
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))) =
        W.projOn s S
          (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s)) := by
    rw [projReal_projOn, projReal_apply, ← dataWeilRep_ofFinite_realIntegrated, ← projReal_apply,
      projReal_dataVacuum]
  have huniv : (Set.univ : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' Set.univ =
      (S ∪ Tᶜ) ∪ conjPlace ⁻¹' (S ∪ Tᶜ) := by
    ext w
    simp only [T, Set.mem_union, Set.mem_univ, Set.mem_preimage, Set.mem_compl_iff,
      conjPlace_conjPlace, true_or, true_iff]
    tauto
  have h := W.innerSL_dataVacuum_smul_dataVacuum
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s))
  rw [innerSL_dataVacuum_dataWeilRep_dataVacuum, weilMultiplier_ofFinite, projOn_congr W huniv,
    projOn_union, hcompl, hreal] at h
  exact h.symm

/-- **The action on the image of a vacuum projection**: if `g ∈ G_f` is `1` outside `S ∪ conj S`
and `P^S f = f`, then `P^S ω_V(g) f = (conj Δ_f(g))⁻¹ · f`, where `conj Δ_f(g) = Δ_f(g⁻¹)`. -/
theorem projOn_dataWeilRep_ofFinite {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    {f : W.spaceOfData s} (hf : W.projOn s S f = f) :
    W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) =
      (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹ • f := by
  classical
  set T := S ∪ conjPlace ⁻¹' S
  set c := (conj (W.finMultiplier (g : GL n 𝔸ᶠ[E])))⁻¹
  refine sub_eq_zero.1 (W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero hf
    (L := W.projOn s S ∘L W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) -
      c • ContinuousLinearMap.id ℂ _) fun P y hy ↦ ?_)
  -- `g` is `1` above the places where `y` is not zero
  have hgy : g • y = y := by
    have hcut := finiteAdelicUnitaryGroup.cutGL_indicatorOne_eq_self_of_mem_supportedOn hg
    have he := isIdempotentElem_indicatorOne (K := E) T
    rw [projectPlaces_eq_smul] at hy
    calc g • y = ((he.cutGL (g : GL n 𝔸ᶠ[E]) : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) *ᵥ y := by
          rw [hcut, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
      _ = y := by
          rw [IsIdempotentElem.val_cutGL, add_mulVec, smul_mulVec, ← mulVec_smul, hy,
            mulVec_zero, zero_add, smul_mulVec, one_mulVec, sub_smul, one_smul,
            hy, sub_zero]
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    sub_eq_zero,
    dataWeilRep_ofFinite_realIntegrated, dataWeilRep_finHeisenbergOp,
    adelicUnitaryGroup.finitePart_ofFinite, hgy, projOn_realIntegrated,
    W.projOn_finHeisenbergOp_of_projectPlaces_eq_zero hy,
    projOn_dataWeilRep_ofFinite_dataVacuum W h₄ h₇ hg, map_smul, map_smul]

/-- **Integral elements act trivially on the image of a vacuum projection**: if `g ∈ K₀` is `1`
outside `S ∪ conj S` and `P^S f = f`, then `ω_V(g) f = f`. -/
theorem dataWeilRep_ofFinite_eq_self {S : Set (HeightOneSpectrum (𝓞 E))}
    {g : finiteAdelicUnitaryGroup E n}
    (hg : g ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S))
    (hk : g ∈ integralAdelicUnitaryGroup E n) {f : W.spaceOfData s} (hf : W.projOn s S f = f) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f = f := by
  have hint : adelicUnitaryGroup.finitePart E s (adelicUnitaryGroup.ofFinite E s g) ∈
      finiteAdelicUnitaryGroup.integralOn E n S := by
    rw [adelicUnitaryGroup.finitePart_ofFinite]
    exact finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn S hk
  calc W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f
      = W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.projOn s S f) := by rw [hf]
    _ = W.projOn s S (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f) :=
        W.dataWeilRep_projOn h₄ h₇ hint f
    _ = f := by
        rw [W.projOn_dataWeilRep_ofFinite h₄ h₇ hg hf, W.finMultiplier_eq_one_of_mem hk, map_one,
          inv_one, one_smul]

/-! ### The moved vacuum -/

/-- `ω_V(g) ω_V(g⁻¹) f = f`. -/
@[simp]
theorem dataWeilRep_dataWeilRep_inv (g : adelicUnitaryGroup E s) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g (W.dataWeilRep s h₄ h₇ g⁻¹ f) = f := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- **The moved vacuum as a mean**: `ω_V(g) vac = Δ_f(g) · ∫_{Ôⁿ} ϱ_f(g y) vac dλ(y)` for
`g ∈ G_f`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_integral (g : finiteAdelicUnitaryGroup E n) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
      W.finMultiplier (g : GL n 𝔸ᶠ[E]) •
        ∫ y in (Ôⁿ : Set (n → 𝔸ᶠ[E])), W.finHeisenbergOp s (g • y) (W.dataVacuum s)
          ∂finiteVectorMeasure (𝓞 E) E n := by
  -- `vac = Δ_f(g) · P^{all} ω_V(g⁻¹) vac`
  have h := W.projOn_dataWeilRep_ofFinite_dataVacuum (s := s) h₄ h₇
    (by rw [Set.univ_union]; exact finiteAdelicUnitaryGroup.mem_supportedOn_univ g⁻¹)
  rw [Subgroup.coe_inv, finMultiplier_coe_inv, Complex.conj_conj] at h
  have hvac : W.dataVacuum s = W.finMultiplier (g : GL n 𝔸ᶠ[E]) •
      W.projOn s Set.univ (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)
        (W.dataVacuum s)) := by
    rw [h, smul_smul, mul_inv_cancel₀ (W.finMultiplier_ne_zero _), one_smul]
  conv_lhs => rw [hvac]
  rw [map_smul, W.map_projOn]
  congr 1
  refine setIntegral_congr_fun (isOpen_piIntegralAdeles _ _ _).measurableSet fun y _ ↦ ?_
  rw [Set.univ_union, projectPlaces_univ, dataWeilRep_finHeisenbergOp,
    adelicUnitaryGroup.finitePart_ofFinite, map_inv, dataWeilRep_dataWeilRep_inv]

/-- **The moved vacuum as a sum over a finite quotient**: for `g ∈ G_f` and representatives
`r q ∈ Ôⁿ` of the classes `q ∈ Ôⁿ / (Ôⁿ ∩ g⁻¹Ôⁿ)`,
`ω_V(g) vac = (Δ_f(g) / |Δ_f(g)|²) · Σ_q ϱ_f(g (r q)) vac`. -/
theorem dataWeilRep_ofFinite_dataVacuum_eq_finsum (g : finiteAdelicUnitaryGroup E n)
    {r : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ → Ôⁿ}
    (hr : ∀ q, (r q : Ôⁿ ⧸ (Ôⁿ.comap
      ((g : GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ) = q) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) =
      (W.finMultiplier (g : GL n 𝔸ᶠ[E]) /
          ((‖W.finMultiplier (g : GL n 𝔸ᶠ[E])‖ ^ 2 : ℝ) : ℂ)) •
        ∑ᶠ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s) := by
  generalize hK : (Ôⁿ.comap ((g : GL n 𝔸ᶠ[E]) :
    Matrix n n 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom).addSubgroupOf Ôⁿ = K at r hr
  have hmemK (x : Ôⁿ) : x ∈ K ↔ g • (x : n → 𝔸ᶠ[E]) ∈ Ôⁿ := by
    rw [← hK, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  have hidx : K.index = finiteAdelicUnitaryGroup.relIndexLattice g := by
    rw [← hK, finiteAdelicUnitaryGroup.relIndexLattice_def, AddSubgroup.relIndex]
  let : Fintype (Ôⁿ ⧸ K) := AddSubgroup.fintypeOfIndexNeZero <| by
    rw [hidx]
    exact finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g
  have hcard : Fintype.card (Ôⁿ ⧸ K) = finiteAdelicUnitaryGroup.relIndexLattice g := by
    rw [← hidx, AddSubgroup.index, Nat.card_eq_fintype_card]
  -- `ϱ_f(g y) vac` only depends on the class of `y ∈ Ôⁿ` modulo `Ôⁿ ∩ g⁻¹Ôⁿ`
  have hconst (x y : n → 𝔸ᶠ[E]) (hx : x ∈ Ôⁿ) (hy : y ∈ Ôⁿ) (hgy : g • y ∈ Ôⁿ) :
      W.finHeisenbergOp s (g • (x + y)) (W.dataVacuum s) =
        W.finHeisenbergOp s (g • x) (W.dataVacuum s) := by
    have h := congrArg (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g))
      (W.finHeisenbergOp_finHeisenbergOp_of_mem s hx hy
        (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) (W.dataVacuum s)))
    simp only [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite,
      map_inv, dataWeilRep_dataWeilRep_inv, W.finHeisenbergOp_dataVacuum s hgy] at h
    exact h.symm
  -- the quotient map is locally constant, as `Ôⁿ ∩ g⁻¹Ôⁿ` is open
  have hπ : IsLocallyConstant (QuotientAddGroup.mk' K) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
    have hopen : IsOpen {x' : Ôⁿ | -x + x' ∈ K} := by
      simp only [hmemK]
      exact (isOpen_piIntegralAdeles _ _ _).preimage
        (continuous_const.matrix_mulVec (continuous_subtypeVal.comp
          (continuous_const.add continuous_id)))
    filter_upwards [hopen.mem_nhds (by simp)] with x' hx'
    exact (QuotientAddGroup.eq.2 hx').symm
  have hrep (x : Ôⁿ) : W.finHeisenbergOp s (g • (x : n → 𝔸ᶠ[E])) (W.dataVacuum s) =
      W.finHeisenbergOp s (g • (r (QuotientAddGroup.mk' K x) : n → 𝔸ᶠ[E])) (W.dataVacuum s) := by
    have hq : -x + r (QuotientAddGroup.mk' K x) ∈ K := QuotientAddGroup.eq.1 (hr _).symm
    have hq' : g • (-(x : n → 𝔸ᶠ[E]) + r (QuotientAddGroup.mk' K x)) ∈ Ôⁿ := by
      simpa only [AddSubgroup.coe_add, AddSubgroup.coe_neg] using (hmemK _).1 hq
    have h := hconst x (-(x : n → 𝔸ᶠ[E]) + r (QuotientAddGroup.mk' K x)) x.property
      (add_mem (neg_mem x.property) (r _).property) hq'
    rwa [add_neg_cancel_left, eq_comm] at h
  have hsum : Fintype.card (Ôⁿ ⧸ K) • ∫ y in (Ôⁿ : Set (n → 𝔸ᶠ[E])),
        W.finHeisenbergOp s (g • y) (W.dataVacuum s) ∂finiteVectorMeasure (𝓞 E) E n =
      (finiteVectorMeasure (𝓞 E) E n).real (Ôⁿ : Set (n → 𝔸ᶠ[E])) •
        ∑ q, W.finHeisenbergOp s (g • (r q : n → 𝔸ᶠ[E])) (W.dataVacuum s) :=
    card_smul_setIntegral_eq_measureReal_smul_sum (isOpen_piIntegralAdeles _ _ _)
      ((finiteVectorMeasure_piIntegralAdeles _ _ _).trans_ne ENNReal.one_ne_top)
      (QuotientAddGroup.mk'_surjective K) hπ hrep
  rw [measureReal_piIntegralAdeles, one_smul, hcard] at hsum
  rw [W.dataWeilRep_ofFinite_dataVacuum_eq_integral h₄ h₇, finsum_eq_sum_of_fintype, ← hsum,
    norm_finMultiplier_sq_eq_relIndexLattice, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    Complex.ofReal_natCast, div_mul_cancel₀ _
      (Nat.cast_ne_zero.2 (finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g))]

/-! ### The finite part -/

/-- **The finite part is stable under `G_f`**: `ω_V(g) f ∈ 𝒮_f(V)` for `g ∈ G_f` and
`f ∈ 𝒮_f(V)`. -/
theorem dataWeilRep_ofFinite_mem_finitePart (g : finiteAdelicUnitaryGroup E n)
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) f ∈ W.finitePart s := by
  classical
  -- `ω_V(g) vac` is a finite combination of translates of the vacuum
  have hvac : W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) ∈
      W.finitePart s := by
    rw [W.dataWeilRep_ofFinite_dataVacuum_eq_finsum h₄ h₇ g (r := Quotient.out)
      fun q ↦ Quotient.out_eq q]
    exact Submodule.smul_mem _ _ (finsum_induction (· ∈ W.finitePart s) (zero_mem _)
      (fun _ _ ↦ add_mem) fun q ↦ W.finHeisenbergOp_vacuum_mem_finitePart s _)
  rw [finitePart_def] at hf
  refine Submodule.span_le (p := (W.finitePart s).comap
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g)).toLinearMap)
    |>.2 (Set.range_subset_iff.2 fun z ↦ ?_) hf
  simp only [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    dataWeilRep_finHeisenbergOp]
  exact W.finHeisenbergOp_mem_finitePart s _ hvac

/-- **The vectors of the finite part are smooth**: for `f ∈ 𝒮_f(V)`, `ω_V(k) f = f` for all `k`
in a neighbourhood of `1` in `G_f`. -/
theorem eventually_dataWeilRep_ofFinite_eq_self {f : W.spaceOfData s} (hf : f ∈ W.finitePart s) :
    ∀ᶠ k in 𝓝 (1 : finiteAdelicUnitaryGroup E n),
      W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s k) f = f := by
  rw [finitePart_def] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    -- near `1`, `k ∈ K₀` fixes the vacuum and `ϱ_f(k z) vac = ϱ_f(z) vac`
    have hcont : Continuous fun k : finiteAdelicUnitaryGroup E n ↦ k • z := by
      refine ((adelicUnitaryGroup.continuous_ofFinite (E := E) s).smul
        (continuous_const (y := z))).congr fun k ↦ ?_
      rw [Pi.smul_apply', adelicUnitaryGroup.smul_finite_def,
        adelicUnitaryGroup.finitePart_ofFinite]
    have hloc := (W.isLocallyConstant_finHeisenbergOp_dataVacuum s).comp_continuous hcont
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 hloc 1,
      (isOpen_integralAdelicUnitaryGroup E n).mem_nhds (one_mem _)] with k hkz hk
    rw [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite,
      W.dataWeilRep_ofFinite_eq_self h₄ h₇
        (by rw [Set.univ_union]; exact finiteAdelicUnitaryGroup.mem_supportedOn_univ k) hk
        W.projOn_dataVacuum]
    simpa using hkz
  | zero => exact Eventually.of_forall fun _ ↦ map_zero _
  | add f g _ _ hf hg =>
    filter_upwards [hf, hg] with k hkf hkg
    rw [map_add, hkf, hkg]
  | smul a f _ hf =>
    filter_upwards [hf] with k hk
    rw [map_smul, hk]

/-- **Vectors fixed by a moved lattice are multiples of the moved vacuum**: if `f ∈ 𝒮_f(V)` is
fixed by `ϱ_f(g y)` for every `y ∈ Ôⁿ`, where `g ∈ G_f`, then `f = c · ω_V(g) vac` for some
`c ∈ ℂ`. -/
theorem exists_eq_smul_dataWeilRep_ofFinite_dataVacuum {g : finiteAdelicUnitaryGroup E n}
    {f : W.spaceOfData s} (hf : f ∈ W.finitePart s)
    (hfix : ∀ y ∈ Ôⁿ, W.finHeisenbergOp s (g • y) f = f) :
    ∃ c : ℂ,
      f = c • W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g) (W.dataVacuum s) := by
  -- `ω_V(g⁻¹) f` is fixed by `Ôⁿ` and by `pr_∞`, hence a multiple of the vacuum
  have hfin : W.projOn s Set.univ
      (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f) =
        W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f := by
    refine W.map_projOn_eq_const (.id ℂ _) fun y hy ↦ ?_
    rw [Set.univ_union, projectPlaces_univ, ContinuousLinearMap.id_apply]
    have h := congrArg (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹)) (hfix y hy)
    rwa [dataWeilRep_finHeisenbergOp, adelicUnitaryGroup.finitePart_ofFinite, inv_smul_smul] at h
  have hreal := W.projReal_eq_self_of_mem_finitePart s
    (W.dataWeilRep_ofFinite_mem_finitePart h₄ h₇ g⁻¹ hf)
  have hvac := W.innerSL_dataVacuum_smul_dataVacuum
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f)
  rw [hfin, hreal] at hvac
  refine ⟨ReproducingModel.innerSL (W.dataVacuum s)
    (W.dataWeilRep s h₄ h₇ (adelicUnitaryGroup.ofFinite E s g⁻¹) f), ?_⟩
  rw [← map_smul, hvac, map_inv, dataWeilRep_dataWeilRep_inv]

end TauCeti.WeilData
