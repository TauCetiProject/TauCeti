/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain

/-!
# Approximation of an invariant form by its mean over a short isotropic subspace

Let `E` be a CM field containing primitive fourth and seventh roots of unity, `V = (J, x)` a
hermitian space over `E` with an adelic frame of signs `s`, `W` Weil data, `ω` the adelic Weil
representation of `G(s)` on the space of data `𝒮(V)` and `f₀ ∈ 𝒮_f(V)` a vector of the finite
part. Let `z_i` (`i ∈ κ`, a finite set) be vectors of the lattice of `V` moved by `g ∈ G(s)` of
length at most `δ`, spanning a subspace `Z` that is isotropic for `J`, and let `Λ` be a bounded
form on `𝒮(V)` invariant under the operators `ϱ (x⁻¹ γ)`, `γ ∈ Z`, with mean `Λ₀` over
`Z(𝔸) / Z(E)` for a right-invariant probability measure, the measurable structure of the quotient
making open sets and translations measurable. Then, for Fock vectors `v` of the real coordinates
with finite moment `M_l(v)`,
`|(Λ - Λ₀)(ω(g)(v ⊗ f₀))| ≤ C ‖Λ ∘ ω(g)‖ δ ^ l M_l(v)`, with `C` depending only on `W`, `f₀`,
`l` and `κ`, the same for all spaces `V` of signs `s`
(`TauCeti.FramedHermitianSpace.exists_norm_sub_subspaceMean_apply_le`).

The key step is that, modulo the rational points of `Z`, every adelic point of `Z` acts on
`v ⊗ f₀` in the coordinates of a moved space as a Fock translation of `v` of size `O(δ)`
(`TauCeti.WeilData.exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq`): the coefficients
of an adelic point along the `z i` are reduced modulo `E` to `ρ` times adeles with bounded
infinite part and integral finite part, for the image `ρ ∈ E` of a nonzero `r ∈ 𝓞_E` such that the
finite vectors `r Ôⁿ` fix `f₀`
(`TauCeti.WeilData.exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self`). The estimate then
follows from the moment bound for linear forms controlled by short Heisenberg differences
(`TauCeti.Fock.exists_enorm_le_mul_moment_of_norm_sub_le`), as `Λ - Λ₀` is the mean of the
differences of `Λ` along `Z(𝔸)` (`TauCeti.FramedHermitianSpace.norm_sub_subspaceMean_apply_le`)
and `‖Λ₀ ∘ ω(g)‖ ≤ ‖Λ ∘ ω(g)‖`.

## Main results

* `TauCeti.WeilData.exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq`: adelic points of
  a span of short lattice vectors act on `v ⊗ f₀` as short Fock translations, up to rational
  points.
* `TauCeti.FramedHermitianSpace.dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm`:
  `ω(g) ϱ((x g)⁻¹ a) = ϱ(x⁻¹ a) ω(g)`.
* `TauCeti.FramedHermitianSpace.norm_subspaceMean_comp_dataWeilRep_le`: `Λ₀ ∘ ω(g)` is the mean of
  `Λ ∘ ω(g)` for the moved space, so `‖Λ₀ ∘ ω(g)‖ ≤ ν(Z(𝔸) / Z(E)) ‖Λ ∘ ω(g)‖`.
* `TauCeti.FramedHermitianSpace.exists_norm_sub_subspaceMean_apply_le`: the approximation of `Λ`
  by its mean `Λ₀`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 263-300 and 411-597
(`New.Space.mem_adelicPoints_span_range_iff`, `New.exists_toAdele_add_eq_nsmul`,
`New.Space.exists_rho_eq_realHeisenbergOp`, `New.Space.rho_omega`,
`New.Space.exists_norm_le_of_differences`, `New.Space.exists_norm_sub_subspaceMean_le`). Their
supporting steps live next to the APIs they extend: the span criterion is
`Submodule.mem_adelicPoints_span_range_iff` in `Global/Adeles/CompactQuotient/Subspace.lean`, the
bounded representatives of `New.exists_toAdele_add_eq_nsmul` are
`TauCeti.GlobalNumberFields.exists_forall_exists_norm_fst_sub_algebraMap_le` in
`Global/Adeles/FundamentalDomain.lean`, the moved frame coordinates of `New.Space.rho_omega` are
`TauCeti.FramedHermitianSpace.frameCoords_smul_symm_apply` in `AdelicFrame/MovedSpace.lean`, the
action on `v ⊗ f` is `dataHeisenbergRep_realIntegrated_of_dataHeisenbergRep_snd_eq_self` in
`SpaceOfData.lean`, the coordinate bounds are `norm_inv_frame_mulVec_sum_apply_le` in
`ArchimedeanCoordinates.lean` and `norm_realCoord_symm_le` in `RealCoordinates.lean`,
`New.Space.exists_rho_nsmul_eq_self` is `exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self` in
`SpaceOfData/FinImageApprox.lean`, and the mean of differences is `norm_sub_subspaceMean_apply_le`
in `SpaceOfData/SubspaceMean/Basic.lean`, the case of the adelic points of `Z` of
`TauCeti.HeisenbergDatum.Representation.norm_sub_isotropicMean_apply_le`. There the reduction uses
a natural number `M`; here a nonzero `r ∈ 𝓞_E`. The differences step is part of the proof of
`exists_norm_sub_subspaceMean_apply_le`, where the mean is
`TauCeti.FramedHermitianSpace.subspaceMean` for a right-invariant probability measure.
-/

public section

open MeasureTheory NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing

namespace TauCeti

/-! ### Short adelic points act as short real translations -/

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} [DecidableEq (InfinitePlace E)]

omit [DecidableEq (InfinitePlace E)] in
/-- If `ϱ(0, r u)` fixes `f` for every `u ∈ Ôⁿ`, then so does `ϱ(0, x_f⁻¹ ∑ (r w i) • z i)` for
lattice vectors `z i` of `V` and integral finite adeles `w i`. -/
theorem dataHeisenbergRep_inv_frame_mulVec_sum_eq_self (V : FramedHermitianSpace E s)
    {κ : Type*} [Fintype κ] {f : W.spaceOfData s} {r : 𝓞 E}
    (h_fix : ∀ u ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι,
      W.dataHeisenbergRep s (0, algebraMap (𝓞 E) 𝔸ᶠ[E] r • u) f = f)
    {z : κ → ι → E} (hz : ∀ i, z i ∈ V.lattice) {w : κ → 𝔸ᶠ[E]}
    (hw : ∀ i, w i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    W.dataHeisenbergRep s (0, (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
      ∑ i, (algebraMap (𝓞 E) 𝔸ᶠ[E] r * w i) • (algebraMap E 𝔸ᶠ[E] ∘ z i)) f = f := by
  have h_int : ∑ i, w i • ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ z i)) ∈
      FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι :=
    sum_mem fun i _ ↦ FiniteAdeleRing.mem_piIntegralAdeles.2 fun k ↦
      mul_mem (hw i) ((V.mem_lattice_iff.1 (hz i)) k)
  have h_eq : (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
      ∑ i, (algebraMap (𝓞 E) 𝔸ᶠ[E] r * w i) • (algebraMap E 𝔸ᶠ[E] ∘ z i) =
      algebraMap (𝓞 E) 𝔸ᶠ[E] r • ∑ i, w i • ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ z i)) := by
    simp only [mulVec_sum, mulVec_smul, Finset.smul_sum, smul_smul]
  rw [h_eq]
  exact h_fix _ h_int

/-- Let `f₀` lie in the finite part of the space of data and let `κ` be finite. There is `C ≥ 0`
such that, for every hermitian space `V` with an adelic frame of signs `s` and lattice vectors
`z i` (`i ∈ κ`) of `V` of length at most `δ`, every adelic point `a` of the span `Z` of the `z i`
has a rational translate `γ + a`, `γ ∈ Z`, whose operator `ϱ (x⁻¹ (γ + a))` acts on `v ⊗ f₀` as
the Fock translation `ϱ(y)` of `v`, for a vector `y` of the real coordinates with
`‖y‖ ≤ C δ`. -/
theorem exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq {f₀ : W.spaceOfData s}
    (hf₀ : f₀ ∈ W.finitePart s) (κ : Type*) [Finite κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : FramedHermitianSpace E s) (δ : ℝ) (z : κ → ι → E),
      (∀ i, z i ∈ V.lattice) → (∀ i, V.vectorLength (z i) ≤ δ) →
      ∀ a ∈ (Submodule.span E (Set.range z)).adelicPoints,
      ∃ γ ∈ Submodule.span E (Set.range z), ∃ y : InfinitePlace E × ι → ℂ, ‖y‖ ≤ C * δ ∧
        ∀ v, W.dataHeisenbergRep s
            (V.frameCoords.symm (algebraMap E 𝔸[E] ∘ γ + a))
            (W.realIntegrated s v f₀) =
          W.realIntegrated s (ReproducingModel.heisenbergRep y v) f₀ := by
  have := Fintype.ofFinite κ
  obtain ⟨r, hr, h_fix⟩ := W.exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self hf₀
  set ρ : E := algebraMap (𝓞 E) E r
  have hρ : ρ ≠ 0 := by simpa [ρ] using hr
  obtain ⟨R, hR₀, hR⟩ := GlobalNumberFields.exists_forall_exists_norm_fst_sub_algebraMap_le E
  let M : ℝ := ∑ w : InfinitePlace E, ‖algebraMap E (InfiniteAdeleRing E) ρ w‖
  refine ⟨(∑ w : InfinitePlace E, (W.realScale w)⁻¹) * (Fintype.card κ * (M * R)),
    mul_nonneg (Finset.sum_nonneg fun w _ ↦ (inv_pos.2 (W.realScale_pos w)).le)
      (by positivity), ?_⟩
  intro V δ z hz_mem hz_len a ha
  -- Write `a = ∑ c i • z i` and reduce `ρ⁻¹ c i` modulo `E` to `w i`, so `c i ≡ ρ w i`.
  obtain ⟨c, rfl⟩ := Submodule.mem_adelicPoints_span_range_iff.1 ha
  choose b hb_le hb_int using fun i ↦ hR (algebraMap E 𝔸[E] ρ⁻¹ * c i)
  set w : κ → 𝔸[E] := fun i ↦ algebraMap E 𝔸[E] ρ⁻¹ * c i - algebraMap E 𝔸[E] (b i)
  have hc (i : κ) : c i = algebraMap E 𝔸[E] ρ * w i + algebraMap E 𝔸[E] (ρ * b i) := by
    simp only [w, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hρ, map_one, one_mul,
      sub_add_cancel]
  refine ⟨-∑ i, (ρ * b i) • z i, neg_mem (sum_mem fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), ?_⟩
  -- The vector `x⁻¹ (γ + a)` is `x⁻¹ ∑ (ρ w i) • z i`.
  have h_vec : V.frameCoords.symm (algebraMap E 𝔸[E] ∘ (-∑ i, (ρ * b i) • z i) +
      ∑ i, c i • fun k ↦ algebraMap E 𝔸[E] (z i k)) =
      ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        ∑ i, (algebraMap E (InfiniteAdeleRing E) ρ * (w i).1) •
          (algebraMap E (InfiniteAdeleRing E) ∘ z i),
      (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        ∑ i, (algebraMap E 𝔸ᶠ[E] ρ * (w i).2) • (algebraMap E 𝔸ᶠ[E] ∘ z i)) := by
    rw [FramedHermitianSpace.frameCoords_symm_apply]
    congr 2 <;> funext k <;>
      simp [hc, Finset.sum_add_distrib, add_mul, mul_assoc, AdeleRing.algebraMap_fst_def,
        AdeleRing.algebraMap_snd_def]
  rw [h_vec]
  refine ⟨_, ?_, W.dataHeisenbergRep_realIntegrated_of_dataHeisenbergRep_snd_eq_self s ?_⟩
  · -- Its real coordinates have size `O(δ)`.
    have h_nonneg : 0 ≤ Fintype.card κ * (M * R) * δ := by
      rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i⟩⟩
      · simp
      · exact mul_nonneg (by positivity) ((V.vectorLength_nonneg _).trans (hz_len i))
    refine (W.norm_realCoord_symm_le h_nonneg fun k u ↦ V.norm_inv_frame_mulVec_sum_apply_le z _
      hz_len k u fun i ↦ ?_).trans_eq (by ring)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun w ↦
      ‖algebraMap E (InfiniteAdeleRing E) ρ w‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u))
      (hb_le i u) (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · -- Its finite coordinates are `r` times an integral vector, which fixes `f₀`.
    rw [← IsScalarTower.algebraMap_apply]
    exact W.dataHeisenbergRep_inv_frame_mulVec_sum_eq_self V h_fix hz_mem hb_int

end WeilData

/-! ### The approximation by the mean -/

namespace FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

omit [DecidableEq (InfinitePlace E)] in
/-- `ω(g)` carries `ϱ` in the frame coordinates of the moved space `V · g` to `ϱ` in those of `V`:
`ω(g) ϱ((x g)⁻¹ a) f = ϱ(x⁻¹ a) ω(g) f`. -/
theorem dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm (g : adelicUnitaryGroup E s)
    (a : ι → 𝔸[E]) (f : W.spaceOfData s) :
    W.dataWeilRep s h₄ h₇ g
        (W.dataHeisenbergRep s ((MulOpposite.op g • V).frameCoords.symm a) f) =
      W.dataHeisenbergRep s (V.frameCoords.symm a) (W.dataWeilRep s h₄ h₇ g f) := by
  rw [WeilData.dataWeilRep_dataHeisenbergRep, frameCoords_smul_symm_apply, MulOpposite.unop_op,
    smul_inv_smul]

variable {Z : Submodule E (ι → E)} (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0)
  {ℓ : W.spaceOfData s →L[ℂ] ℂ}
  (hℓ : ∀ γ ∈ Z, ∀ f, ℓ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = ℓ f)
  [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
  (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsFiniteMeasure ν]

omit [DecidableEq (InfinitePlace E)] in
/-- The mean `Λ₀` of `Λ` composed with `ω(g)` is the mean of `Λ ∘ ω(g)` for the moved space
`V · g`, so `‖Λ₀ ∘ ω(g)‖ ≤ ν(Z(𝔸) / Z(E)) ‖Λ ∘ ω(g)‖`. -/
theorem norm_subspaceMean_comp_dataWeilRep_le (g : adelicUnitaryGroup E s) :
    ‖V.subspaceMean W hZ hℓ ν ∘L W.dataWeilRep s h₄ h₇ g‖ ≤
      ν.real Set.univ * ‖ℓ ∘L W.dataWeilRep s h₄ h₇ g‖ := by
  have hℓ' (γ : ι → E) (hγ : γ ∈ Z) (f : W.spaceOfData s) :
      (ℓ ∘L W.dataWeilRep s h₄ h₇ g)
          (W.dataHeisenbergRep s ((MulOpposite.op g • V).rationalVectors γ) f) =
        (ℓ ∘L W.dataWeilRep s h₄ h₇ g) f := by
    rw [ContinuousLinearMap.comp_apply, rationalVectors_eq_frameCoords_symm,
      dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm, ← rationalVectors_eq_frameCoords_symm,
      hℓ γ hγ, ContinuousLinearMap.comp_apply]
  have hZ' : ∀ γ ∈ Z, ∀ η ∈ Z, (MulOpposite.op g • V).gramForm γ η = 0 := by
    simpa only [gramForm_apply, gram_smul] using hZ
  have h_eq : V.subspaceMean W hZ hℓ ν ∘L W.dataWeilRep s h₄ h₇ g =
      (MulOpposite.op g • V).subspaceMean W hZ' hℓ' ν := by
    ext f
    simp only [ContinuousLinearMap.comp_apply, subspaceMean_apply,
      dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm]
  rw [h_eq]
  exact norm_subspaceMean_le _ _ _ _ _

/-- **Approximation by the mean over a short isotropic subspace.** Let `E` contain primitive
fourth and seventh roots of unity, `f₀` lie in the finite part of the space of data, `l ∈ ℕ` and
`κ` finite. There is `C ≥ 0` such that, for every hermitian space `V` with an adelic frame of
signs `s`, every `g ∈ G(s)`, `δ ≥ 0` and vectors `z i` (`i ∈ κ`) of the lattice of `V · g` of
length at most `δ` spanning a subspace `Z` isotropic for `J`, every bounded form `Λ` with
`Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, every right-invariant probability measure on `Z(𝔸) / Z(E)`
for a measurable structure in which open sets and translations are measurable, with `Λ₀` the mean of
`Λ` for it, and every Fock vector `v` of the real coordinates with finite moment `M_l(v)`:
`‖(Λ - Λ₀) (ω(g) (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω(g)‖ δ ^ l M_l(v)`. -/
theorem exists_norm_sub_subspaceMean_apply_le {f₀ : W.spaceOfData s}
    (hf₀ : f₀ ∈ W.finitePart s) (l : ℕ) (κ : Type*) [Finite κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : FramedHermitianSpace E s) (g : adelicUnitaryGroup E s) (δ : ℝ)
      (z : κ → ι → E) (Z : Submodule E (ι → E)), 0 ≤ δ →
      (∀ i, z i ∈ (MulOpposite.op g • V).lattice) →
      (∀ i, (MulOpposite.op g • V).vectorLength (z i) ≤ δ) →
      Submodule.span E (Set.range z) = Z →
      ∀ (hZ : ∀ γ ∈ Z, ∀ η ∈ Z, V.gramForm γ η = 0) (ℓ : W.spaceOfData s →L[ℂ] ℂ)
        (hℓ : ∀ γ ∈ Z, ∀ f, ℓ (W.dataHeisenbergRep s (V.rationalVectors γ) f) = ℓ f)
        [MeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
        [OpensMeasurableSpace (Z.adelicPoints ⧸ Z.rationalPoints)]
        [MeasurableAdd (Z.adelicPoints ⧸ Z.rationalPoints)]
        (ν : Measure (Z.adelicPoints ⧸ Z.rationalPoints)) [IsProbabilityMeasure ν]
        [ν.IsAddRightInvariant]
        (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)), Fock.moment l v ≠ ⊤ →
        ‖(ℓ - V.subspaceMean W hZ hℓ ν) (W.dataWeilRep s h₄ h₇ g (W.realIntegrated s v f₀))‖ ≤
          C * ‖ℓ ∘L W.dataWeilRep s h₄ h₇ g‖ * δ ^ l * (Fock.moment l v).toReal := by
  obtain ⟨C, hC, h_fock⟩ :=
    Fock.exists_enorm_le_mul_moment_of_norm_sub_le (ε := Fock.blockSign (InfinitePlace E) s) l
  obtain ⟨C₀, hC₀, h_real⟩ :=
    W.exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq hf₀ κ
  let J : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) →L[ℂ] W.spaceOfData s :=
    (W.realIntegrated s).flip f₀
  refine ⟨2 * C * ‖J‖ * C₀ ^ l, by positivity, ?_⟩
  rintro V g δ z _ hδ hz_mem hz_len rfl hZ ℓ hℓ _ _ _ ν _ _ v hv
  set ω := W.dataWeilRep s h₄ h₇ g
  let L := ((ℓ - V.subspaceMean W hZ hℓ ν) ∘L ω) ∘L J
  have hL (f) : L f = (ℓ - V.subspaceMean W hZ hℓ ν) (ω (W.realIntegrated s f f₀)) := by
    simp [L, J]
  -- Up to a rational point `γ`, which `Λ` and `Λ₀` ignore, `ϱ (x⁻¹ a)` for `a ∈ Z(𝔸)` passes
  -- through `ω(g)` as a short Fock translation `ϱ(y)`.
  have h_shift (f : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) {a : ι → 𝔸[E]}
      (ha : a ∈ (Submodule.span E (Set.range z)).adelicPoints) :
      ∃ y : InfinitePlace E × ι → ℂ, ‖y‖ ≤ C₀ * δ ∧
        ℓ (ω (W.realIntegrated s f f₀)) - ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a)
          (ω (W.realIntegrated s f f₀))) = L f - L (ReproducingModel.heisenbergRep y f) := by
    obtain ⟨γ, hγ, y, hy, h_eq⟩ := h_real (MulOpposite.op g • V) δ z hz_mem hz_len a ha
    have hγ' : algebraMap E 𝔸[E] ∘ γ ∈ (Submodule.span E (Set.range z)).adelicPoints :=
      Submodule.algebraMap_comp_mem_adelicPoints hγ
    refine ⟨y, hy, ?_⟩
    rw [hL, hL, _root_.sub_apply, _root_.sub_apply, ← h_eq,
      dataWeilRep_dataHeisenbergRep_frameCoords_smul_symm,
      V.subspaceMean_apply_dataHeisenbergRep W hZ hℓ ν (add_mem hγ' ha),
      V.apply_dataHeisenbergRep_frameCoords_symm_algebraMap_comp_add W hZ hℓ hγ ha]
    ring
  have h_bd := h_fock (C₀ * δ) L v fun _ f B hB ↦ by
    rw [hL]
    exact V.norm_sub_subspaceMean_apply_le W hZ hℓ ν _ fun a ha ↦ by
      obtain ⟨y, hy, h⟩ := h_shift f ha
      exact h ▸ hB y hy
  -- `‖(Λ - Λ₀) ∘ ω(g)‖ ≤ 2 ‖Λ ∘ ω(g)‖`, as `‖Λ₀ ∘ ω(g)‖ ≤ ‖Λ ∘ ω(g)‖`.
  have hL_norm : ‖L‖ ≤ 2 * ‖ℓ ∘L ω‖ * ‖J‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [ContinuousLinearMap.sub_comp, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      ((V.norm_subspaceMean_comp_dataWeilRep_le W h₄ h₇ hZ hℓ ν g).trans_eq
        (by rw [probReal_univ, one_mul])))
  rw [← hL, ← toReal_eNorm]
  calc (‖L v‖ₑ).toReal
    _ ≤ (ENNReal.ofReal (C * ‖L‖ * (C₀ * δ) ^ l) * Fock.moment l v).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv) h_bd
    _ = C * ‖L‖ * (C₀ * δ) ^ l * (Fock.moment l v).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ ≤ C * (2 * ‖ℓ ∘L ω‖ * ‖J‖) * (C₀ * δ) ^ l * (Fock.moment l v).toReal := by gcongr
    _ = 2 * C * ‖J‖ * C₀ ^ l * ‖ℓ ∘L ω‖ * δ ^ l * (Fock.moment l v).toReal := by ring

end FramedHermitianSpace

end TauCeti
