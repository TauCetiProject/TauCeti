/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.SubspaceMean
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox

/-!
# Approximation of an invariant form by its mean over a short isotropic subspace

Let `V = (J, x)` be a hermitian space over a CM field `E` with an adelic frame of signs `s`, `W`
Weil data, `ω` the adelic Weil representation of `G(s)` on the space of data `𝒮(V)` and
`f₀ ∈ 𝒮_f(V)` a vector of the finite part. Let `z_i` (`i ∈ κ`, a finite set) be vectors of the
lattice of `V` moved by `g ∈ G(s)` of length at most `δ`, spanning a subspace `Z` that is isotropic
for `J`, and let `Λ` be a bounded form on `𝒮(V)` invariant under the operators `ϱ (x⁻¹ γ)`,
`γ ∈ Z`, with mean `Λ₀` over `Z(𝔸) / Z(E)`. Then, for Fock vectors `v` of the real coordinates
with finite moment `M_l(v)`,
`|(Λ - Λ₀)(ω(g)(v ⊗ f₀))| ≤ C ‖Λ ∘ ω(g)‖ δ ^ l M_l(v)`, with `C` depending only on `f₀`, `l`
and `κ` (`TauCeti.FramedHermitianSpace.exists_norm_sub_subspaceMean_le`).

The key step is that, modulo the rational points of `Z`, every adelic point of `Z` acts on
`v ⊗ f₀` in the coordinates of a moved space as a Fock translation of `v` of size `O(δ)`
(`TauCeti.WeilData.exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq`): the coefficients
of an adelic point along the `z i` are reduced modulo `E` to `ρ` times adeles with bounded
infinite part and integral finite part, for a nonzero `ρ ∈ E` such that the finite vectors `ρ Ôⁿ`
fix `f₀` (`TauCeti.WeilData.exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self`). The estimate
then follows from the bound of Fock vectors by short differences
(`TauCeti.Fock.exists_enorm_le_mul_moment_of_norm_sub_le`), as `Λ - Λ₀` is the mean of the
differences of `Λ` along `Z(𝔸)` (`TauCeti.FramedHermitianSpace.norm_sub_subspaceMean_apply_le`).

## Main results

* `TauCeti.GlobalNumberFields.exists_forall_exists_norm_fst_sub_algebraMap_le`: every adele has a
  translate by `K` with infinite components of norm at most `R` and integral finite part.
* `Submodule.mem_adelicPoints_span_range_iff`: the adelic points of the span of finitely many
  vectors are their adelic combinations.
* `TauCeti.FramedHermitianSpace.frameCoords_smul_symm_apply`: the coordinates of the moved space
  `V · g` are `g⁻¹ x⁻¹`.
* `TauCeti.WeilData.dataHeisenbergRep_realIntegrated_of_dataHeisenbergRep_snd_eq_self`: if
  `ϱ(0, x_f)` fixes `f`, then `ϱ(x) (v ⊗ f) = ϱ(κ⁻¹ x_∞) v ⊗ f`.
* `TauCeti.WeilData.norm_realCoord_symm_inv_frame_mulVec_sum_le`: the real coordinates of a
  bounded combination of short lattice vectors are small.
* `TauCeti.WeilData.exists_dataHeisenbergRep_frameCoords_symm_realIntegrated_eq`: adelic points of
  a span of short lattice vectors act on `v ⊗ f₀` as short Fock translations, up to rational
  points.
* `TauCeti.FramedHermitianSpace.exists_norm_sub_subspaceMean_le`: the approximation of `Λ` by its
  mean `Λ₀`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 263-300 and 411-597
(`New.Space.mem_adelicPoints_span_range_iff`, `New.exists_toAdele_add_eq_nsmul`,
`New.Space.exists_rho_eq_realHeisenbergOp`, `New.Space.rho_omega`,
`New.Space.exists_norm_le_of_differences`, `New.Space.exists_norm_sub_subspaceMean_le`); its
`New.Space.exists_rho_nsmul_eq_self` is `exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self` in
`SpaceOfData/FinImageApprox.lean`, and the mean of differences is `norm_sub_subspaceMean_apply_le`
in `SpaceOfData/SubspaceMean.lean`. There the reduction uses a natural number `M`; here a nonzero
`ρ ∈ E`. `New.Space.rho_omega` is `TauCeti.WeilData.dataWeilRep_dataHeisenbergRep` with
`frameCoords_smul_symm_apply`, and the differences step is part of the proof of
`exists_norm_sub_subspaceMean_le`, where the mean is `TauCeti.FramedHermitianSpace.subspaceMean`
for a right-invariant probability measure.
-/

public section

open MeasureTheory NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing

/-! ### Bounded representatives of `𝔸[K] / K` -/

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- There is `R ≥ 0` such that every adele has a translate by an element of `K` whose
components at the infinite places have norm at most `R` and whose finite part is integral. -/
theorem exists_forall_exists_norm_fst_sub_algebraMap_le :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : 𝔸[K], ∃ x : K, (∀ w, ‖(a - algebraMap K 𝔸[K] x).1 w‖ ≤ R) ∧
      (a - algebraMap K 𝔸[K] x).2 ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  -- The sup norm of the components is bounded on the compact closure of `F × Ô`.
  obtain ⟨R, hR⟩ := ((isCompact_closure_adeleFundamentalDomain K).image
    (f := fun a : 𝔸[K] ↦ (fun w ↦ a.1 w : (w : InfinitePlace K) → w.Completion))
    (continuous_pi fun w ↦ (continuous_apply w).comp continuous_fst)).isBounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, fun a ↦ ?_⟩
  obtain ⟨x, hx, -⟩ := existsUnique_sub_algebraMap_mem_adeleFundamentalDomain K a
  exact ⟨x, fun w ↦ le_max_of_le_left ((norm_le_pi_norm _ w).trans
    (hR _ ⟨_, subset_closure hx, rfl⟩)), (mem_adeleFundamentalDomain_iff.1 hx).2⟩

end TauCeti.GlobalNumberFields

/-! ### Adelic points of a span -/

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype κ]

/-- The adelic points of the span of finitely many vectors `z i` are the adelic combinations
`∑ i, c i • z i` of the `z i`. -/
theorem mem_adelicPoints_span_range_iff (z : κ → ι → K) (a : ι → 𝔸[K]) :
    a ∈ (span K (Set.range z)).adelicPoints ↔
      ∃ c : κ → 𝔸[K], ∑ i, c i • (fun k ↦ algebraMap K 𝔸[K] (z i k)) = a := by
  have h_span : (span K (Set.range z)).adelicPoints =
      span 𝔸[K] (Set.range fun i k ↦ algebraMap K 𝔸[K] (z i k)) := by
    refine le_antisymm (adelicPoints_le_iff.2 fun x hx ↦ ?_)
      (span_le.2 (Set.range_subset_iff.2 fun i ↦
        algebraMap_comp_mem_adelicPoints (subset_span ⟨i, rfl⟩)))
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact subset_span ⟨i, rfl⟩
    | zero =>
      simp only [Pi.zero_apply, map_zero]
      exact zero_mem _
    | add x y _ _ hx hy => simpa [Pi.add_def] using add_mem hx hy
    | smul c x _ hx =>
      convert smul_mem _ (algebraMap K 𝔸[K] c) hx using 1
      ext
      simp
  rw [h_span, mem_span_range_iff_exists_fun]

end Submodule

namespace TauCeti

/-! ### Coordinates of a moved space -/

namespace FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- The coordinates of the moved space `V · g = (J, x g)` are `g⁻¹ x⁻¹`. -/
theorem frameCoords_smul_symm_apply (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (w : ι → 𝔸[E]) :
    (g • V).frameCoords.symm w = g.unop⁻¹ • V.frameCoords.symm w := by
  rw [frameCoords_symm_apply, frameCoords_symm_apply, adelicUnitaryGroup.smul_def, frame_smul]
  simp [Subgroup.smul_def, Units.smul_def, mulVec_mulVec, _root_.mul_inv_rev]

end FramedHermitianSpace

/-! ### Short adelic points act as short real translations -/

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ} [DecidableEq (InfinitePlace E)]

/-- If `ϱ(0, x_f)` fixes `f`, then `ϱ(x)` acts on `v ⊗ f` as the Fock translation of `v` by the
real coordinates `κ⁻¹ x_∞` of `x`: `ϱ(x) (v ⊗ f) = ϱ(κ⁻¹ x_∞) v ⊗ f`. -/
theorem dataHeisenbergRep_realIntegrated_of_dataHeisenbergRep_snd_eq_self
    {x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])} {f : W.spaceOfData s}
    (hf : W.dataHeisenbergRep s (0, x.2) f = f)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.dataHeisenbergRep s x (W.realIntegrated s v f) =
      W.realIntegrated s (ReproducingModel.heisenbergRep (W.realCoord.symm x.1) v) f := by
  have hx : x = W.realVec (W.realCoord.symm x.1) + W.finVec (W.α⁻¹ • x.2) := by
    rw [realVec_apply, finVec_apply, smul_inv_smul]
    simp
  rw [realIntegrated_heisenbergRep]
  conv_lhs => rw [hx]
  rw [HeisenbergDatum.Representation.apply_add_of_apply_eq_one _
      (W.adelicHeisenbergDatum_realVec_finVec s _ _),
    dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, ← realIntegrated_finHeisenbergOp,
    ← map_smul, ← dataHeisenbergRep_finVec_eq_inv_smul_finHeisenbergOp, finVec_apply,
    smul_inv_smul, hf]

omit [DecidableEq (InfinitePlace E)] in
/-- The real coordinates of `x_∞⁻¹ ∑ c i • z i`, for lattice vectors `z i` (`i ∈ κ`) of length at
most `δ` and coefficients `c i ∈ E_∞` with components of norm at most `R`, have norm at most
`(∑_w κ_w⁻¹) |κ| R δ`. -/
theorem norm_realCoord_symm_inv_frame_mulVec_sum_le (V : FramedHermitianSpace E s)
    {κ : Type*} [Fintype κ] {δ R : ℝ} (z : κ → ι → E) (c : κ → InfiniteAdeleRing E)
    (hz : ∀ i, V.vectorLength (z i) ≤ δ) (hc : ∀ i w, ‖c i w‖ ≤ R) :
    ‖W.realCoord.symm ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        ∑ i, c i • (algebraMap E (InfiniteAdeleRing E) ∘ z i))‖ ≤
      (∑ w : InfinitePlace E, (W.realScale w)⁻¹) * (Fintype.card κ * R * δ) := by
  have h_nonneg : 0 ≤ Fintype.card κ * R * δ := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i⟩⟩
    · simp
    · obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
      exact mul_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans (hc i w)))
        ((V.vectorLength_nonneg _).trans (hz i))
  have h_scale (w : InfinitePlace E) : 0 ≤ (W.realScale w)⁻¹ := (inv_pos.2 (W.realScale_pos w)).le
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun w _ ↦ h_scale w)
    h_nonneg)).2 fun ⟨w, k⟩ ↦ ?_
  rw [realCoord_symm_apply, mulVec_sum, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos w).le, Φ.norm_completionEmbedding]
  simp only [mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (h_scale w)).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun w _ ↦ h_scale w) (Finset.mem_univ w)) h_nonneg)
  rw [Finset.sum_apply]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc])
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hc i w) ((V.norm_inv_frame_mulVec_apply_le_vectorLength _ k w).trans (hz i))
    (norm_nonneg _) ((norm_nonneg _).trans (hc i w))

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
  obtain ⟨ρ, hρ, h_fix⟩ := W.exists_ne_zero_forall_dataHeisenbergRep_smul_eq_self hf₀
  obtain ⟨R, hR₀, hR⟩ := GlobalNumberFields.exists_forall_exists_norm_fst_sub_algebraMap_le E
  let M : ℝ := ∑ w : InfinitePlace E, ‖algebraMap E (InfiniteAdeleRing E) ρ w‖
  refine ⟨(∑ w : InfinitePlace E, (W.realScale w)⁻¹) * (Fintype.card κ * (M * R)),
    mul_nonneg (Finset.sum_nonneg fun w _ ↦ (inv_pos.2 (W.realScale_pos w)).le)
      (by positivity), ?_⟩
  intro V δ z hz_mem hz_len a ha
  -- Write `a = ∑ c i • z i` and reduce `ρ⁻¹ c i` modulo `E` to `w i`, so `c i ≡ ρ w i`.
  obtain ⟨c, rfl⟩ := (Submodule.mem_adelicPoints_span_range_iff z a).1 ha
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
  refine ⟨W.realCoord.symm ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      ∑ i, (algebraMap E (InfiniteAdeleRing E) ρ * (w i).1) •
        (algebraMap E (InfiniteAdeleRing E) ∘ z i)), ?_, fun v ↦ ?_⟩
  · -- Its real coordinates have size `O(δ)`.
    refine (W.norm_realCoord_symm_inv_frame_mulVec_sum_le (R := M * R) V z _ hz_len
      fun i v ↦ ?_).trans_eq (by ring)
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (Finset.single_le_sum (f := fun w ↦
      ‖algebraMap E (InfiniteAdeleRing E) ρ w‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ v))
      (hb_le i v) (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · -- Its finite coordinates are `ρ` times an integral vector, which fixes `f₀`.
    rw [h_vec]
    refine W.dataHeisenbergRep_realIntegrated_of_dataHeisenbergRep_snd_eq_self ?_ v
    have h_int : ∑ i, (w i).2 • ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (algebraMap E 𝔸ᶠ[E] ∘ z i)) ∈ FiniteAdeleRing.piIntegralAdeles (𝓞 E) E ι :=
      sum_mem fun i _ ↦ FiniteAdeleRing.mem_piIntegralAdeles.2 fun k ↦
        mul_mem (hb_int i) ((V.mem_lattice_iff.1 (hz_mem i)) k)
    convert h_fix _ h_int using 3
    simp only [mulVec_sum, mulVec_smul, Finset.smul_sum, smul_smul]

end WeilData

/-! ### The approximation by the mean -/

namespace FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {Φ : CMType E} (W : WeilData Φ)
  [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Approximation by the mean over a short isotropic subspace.** Let `f₀` lie in the finite
part of the space of data, `l ∈ ℕ` and `κ` finite. There is `C ≥ 0` such that, for every
`g ∈ G(s)`, `δ ≥ 0` and vectors `z i` (`i ∈ κ`) of the lattice of `V · g` of length at most
`δ` spanning a subspace `Z` isotropic for `J`, every bounded form `Λ` with
`Λ (ϱ (x⁻¹ γ) f) = Λ f` for `γ ∈ Z`, every right-invariant probability measure on
`Z(𝔸) / Z(E)`, with `Λ₀` the mean of `Λ` for it, and every Fock vector `v` of the real
coordinates with finite moment `M_l(v)`:
`‖(Λ - Λ₀) (ω(g) (v ⊗ f₀))‖ ≤ C ‖Λ ∘ ω(g)‖ δ ^ l M_l(v)`. -/
theorem exists_norm_sub_subspaceMean_le {f₀ : W.spaceOfData s} (hf₀ : f₀ ∈ W.finitePart s)
    (l : ℕ) (κ : Type*) [Finite κ] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : adelicUnitaryGroup E s) (δ : ℝ) (z : κ → ι → E)
      (Z : Submodule E (ι → E)), 0 ≤ δ →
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
  intro g δ z Z hδ hz_mem hz_len hzZ hZ ℓ hℓ _ _ _ ν _ _ v hv
  subst hzZ
  set Λ₀ := V.subspaceMean W hZ hℓ ν
  set ω := W.dataWeilRep s h₄ h₇ g
  have h_inv₀ {a : ι → 𝔸[E]} (ha : a ∈ (Submodule.span E (Set.range z)).adelicPoints)
      (f : W.spaceOfData s) : Λ₀ (W.dataHeisenbergRep s (V.frameCoords.symm a) f) = Λ₀ f :=
    V.subspaceMean_apply_dataHeisenbergRep W hZ hℓ ν ha f
  -- `‖Λ₀ ∘ ω(g)‖ ≤ ‖Λ ∘ ω(g)‖`, as `ϱ (x⁻¹ a)` passes through `ω(g)` and preserves norms.
  have h_norm₀ : ‖Λ₀ ∘L ω‖ ≤ ‖ℓ ∘L ω‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, subspaceMean_apply]
    refine (norm_integral_le_of_norm_le_const (C := ‖ℓ ∘L ω‖ * ‖f‖)
      (.of_forall fun q ↦ ?_)).trans_eq (by simp)
    rw [← smul_inv_smul g (V.frameCoords.symm _), ← WeilData.dataWeilRep_dataHeisenbergRep,
      ← ContinuousLinearMap.comp_apply ℓ ω]
    exact ((ℓ ∘L ω).le_opNorm _).trans_eq (by rw [HeisenbergDatum.Representation.norm_apply])
  have h_norm : ‖(ℓ - Λ₀) ∘L ω‖ ≤ 2 * ‖ℓ ∘L ω‖ := by
    rw [ContinuousLinearMap.sub_comp, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h_norm₀)
  let L := ((ℓ - Λ₀) ∘L ω) ∘L J
  have hL (f) : L f = (ℓ - Λ₀) (ω (W.realIntegrated s f f₀)) := by
    simp [L, J]
  -- A difference along an adelic point of `Z` is a difference along a short Fock translation.
  have h_shift (f : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) {a : ι → 𝔸[E]}
      (ha : a ∈ (Submodule.span E (Set.range z)).adelicPoints) :
      ∃ y : InfinitePlace E × ι → ℂ, ‖y‖ ≤ C₀ * δ ∧
        ℓ (ω (W.realIntegrated s f f₀)) - ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a)
          (ω (W.realIntegrated s f f₀))) = L f - L (ReproducingModel.heisenbergRep y f) := by
    obtain ⟨γ, hγ, y, hy, h_eq⟩ := h_real (MulOpposite.op g • V) δ z hz_mem hz_len a ha
    have hγ' : algebraMap E 𝔸[E] ∘ γ ∈ (Submodule.span E (Set.range z)).adelicPoints :=
      Submodule.algebraMap_comp_mem_adelicPoints hγ
    have h_iso := V.adelicHeisenbergDatum_adelicPointsFrameCoords_eq_one (W.j / 2)
      W.half_j_mem_skewAdjoint hZ ⟨_, hγ'⟩ ⟨a, ha⟩
    simp only [adelicPointsFrameCoords_apply] at h_iso
    rw [frameCoords_smul_symm_apply, MulOpposite.unop_op] at h_eq
    -- Up to the rational point `γ`, which `Λ` and `Λ₀` ignore, `ϱ (x⁻¹ a)` passes through `ω(g)`
    -- as the Fock translation by `y`.
    have hX' : W.dataHeisenbergRep s (V.rationalVectors γ) (W.dataHeisenbergRep s
        (V.frameCoords.symm a) (ω (W.realIntegrated s f f₀))) =
        ω (W.realIntegrated s (ReproducingModel.heisenbergRep y f) f₀) := by
      rw [rationalVectors_eq_frameCoords_symm,
        ← HeisenbergDatum.Representation.apply_add_of_apply_eq_one _ h_iso, ← map_add,
        ← smul_inv_smul g (V.frameCoords.symm _), ← WeilData.dataWeilRep_dataHeisenbergRep, h_eq]
    have h_ℓ : ℓ (W.dataHeisenbergRep s (V.frameCoords.symm a) (ω (W.realIntegrated s f f₀))) =
        ℓ (ω (W.realIntegrated s (ReproducingModel.heisenbergRep y f) f₀)) := by
      rw [← hX', hℓ γ hγ]
    have h_Λ₀ : Λ₀ (W.dataHeisenbergRep s (V.frameCoords.symm a) (ω (W.realIntegrated s f f₀))) =
        Λ₀ (ω (W.realIntegrated s (ReproducingModel.heisenbergRep y f) f₀)) := by
      rw [← hX', rationalVectors_eq_frameCoords_symm, h_inv₀ hγ']
    refine ⟨y, hy, ?_⟩
    rw [hL, hL, _root_.sub_apply, _root_.sub_apply, ← h_ℓ, ← h_Λ₀, h_inv₀ ha]
    ring
  have h_bd := h_fock (C₀ * δ) L v fun _ f B hB ↦ by
    rw [hL]
    exact V.norm_sub_subspaceMean_apply_le W hZ hℓ ν _ fun a ha ↦ by
      obtain ⟨y, hy, h⟩ := h_shift f ha
      exact h ▸ hB y hy
  have hL_norm : ‖L‖ ≤ 2 * ‖ℓ ∘L ω‖ * ‖J‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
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
