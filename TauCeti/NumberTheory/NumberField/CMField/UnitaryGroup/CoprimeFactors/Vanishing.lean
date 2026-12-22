/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Cuspidal
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent.Iwasawa
import TauCeti.MeasureTheory.Group.SliceIntegral
import TauCeti.NumberTheory.HeckeRing.GLn.AdicCompletion
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CoprimeFactors.BlockLocus
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CoprimeFactors.RadicalIntegral
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.SliceDescent
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TotallyDisconnected
import TauCeti.RingTheory.Idempotents.Radical
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.Topology.Instances.Matrix

/-!
# Vanishing of invariant distributions on classes with coprime factors at a split place

Let `E` be a CM field, `G_f` its finite adelic unitary group and `w` a split place, with embedding
`ι_w : GL_n(E_w) → G_f`. Let `A`, `B` be coprime non-units of `E_w[X]`, and let `I` be a linear map
on the test functions on `G_f` that is invariant under conjugation by the image of `ι_w` and only
depends on the values of a test function at the elements `y` for which `y_w` has characteristic
polynomial `A * B`. This file proves that `I` vanishes on every test function that is cuspidal
at `w` (`TauCeti.finiteAdelicUnitaryGroup.map_eq_zero_of_isCuspidalAt_of_isCoprime`).

The proof has three steps.

* The average `ψ` of `φ` over conjugation by `GL_n(O_w)` has `I ψ = I φ`, and its translates by a
  finite family in the unipotent radical `N` of a set `T` of `deg A` coordinates still add up to
  zero.
* The elements `y` whose component `y_w` is block diagonal, with characteristic polynomial `A` on
  the coordinates in `T`, form a slice (`TauCeti.finiteAdelicUnitaryGroup.isSlice_blockLocus`). On
  it, the function `Ψ(g, y) = ψ(ι_w(g) y ι_w(g)⁻¹)` for `g ∈ GL_n(O_w) N`, and `0` for other `g`,
  is a test function. By the Iwasawa decomposition its fibre integral over the block diagonal group
  is a non-zero multiple of `ψ`.
* The integral of `Ψ(g, y)` over `g` vanishes
  (`TauCeti.finiteAdelicUnitaryGroup.integral_indicator_mul_range_radicalHom_eq_zero`), so
  descent to the slice gives `I ψ = 0`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.map_eq_zero_of_isCuspidalAt_of_isCoprime`: the vanishing
  theorem.

## References

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, for
  the vanishing of invariant distributions on classes with coprime factors at a place.

## Attribution

Adapted from https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6
(Apache 2.0), file `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`, declarations
`New.exists_testFunction_eq_indicator_of_isCompact`, `New.exists_testFunction_eq_indicator`,
`New.integral_indicator_iwasawaSet_mul`, `New.isImage_blockLocus_smul`,
`New.measureReal_subgroupOf_localIntGL_ne_zero` and `New.eq_zero_of_coprime_factors`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing LocallyConstant Matrix
  MeasureTheory Multiplicative NumberField Polynomial Representation
open scoped Pointwise

namespace TauCeti

namespace finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- The finite adelic unitary group. -/
local notation "G_f" => finiteAdelicUnitaryGroup E ι

/-- The embedding `ι_w : GL_n(E_w) → G_f` at the split place `w`. -/
local notation "ι_w" => ofSplitPlace E ι w hw

/-- The subgroup `GL_n(O_w)` of `GL_n(E_w)`. -/
local notation "K_w" => MonoidHom.range (GeneralLinearGroup.map (n := ι)
  (ValuationSubring.subtype (adicCompletionIntegers E w)))

omit [IsCMField E] in
private theorem isOpen_integralSubgroup : IsOpen (K_w : Set (GL ι (w.adicCompletion E))) :=
  Valued.isOpen_range_generalLinearGroup_map_valuationSubring ι

omit [IsCMField E] in
private theorem isCompact_integralSubgroup : IsCompact (K_w : Set (GL ι (w.adicCompletion E))) :=
  Valued.isCompact_range_generalLinearGroup_map_valuationSubring ι

/-! ### Averaging a cuspidal function over conjugation by `GL_n(O_w)` -/

/-- The conjugation action of `GL_n(O_w)` on the test functions on `G_f`. -/
private noncomputable def integralConjRep :
    Representation ℂ K_w (compactlySupported ℂ G_f ℂ) :=
  (compactlySupportedRep ℂ (ConjAct G_f) G_f ℂ).comp
    ((ConjAct.toConjAct.toMonoidHom.comp (ι_w)).comp (Subgroup.subtype K_w))

private theorem integralConjRep_apply (k : K_w) (f : compactlySupported ℂ G_f ℂ) (x : G_f) :
    (integralConjRep hw k f).val x = f.val ((ι_w k)⁻¹ * x * ι_w k) := by
  simp [integralConjRep, ConjAct.smul_def]

private instance isSmooth_integralConjRep : (integralConjRep (ι := ι) hw).IsSmooth where
  isOpen_stabilizer f := by
    have hc : Continuous fun k : K_w ↦ ι_w k :=
      (continuous_ofSplitPlace hw).comp continuous_subtypeVal
    -- An element fixing `f` under left and right translation fixes it under conjugation.
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (((((IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRep ℂ G_f G_f ℂ) f).inter
        (IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRightRep ℂ G_f ℂ) f)).preimage
          hc).mem_nhds (by simp [one_mem]))) fun k hk ↦ ?_)
    exact mem_stabilizer.2 ((compactlySupportedRep_conjAct (ι_w k) f).trans
      ((congrArg _ (mem_stabilizer.1 hk.2)).trans (mem_stabilizer.1 hk.1)))

/-- **Averaging a cuspidal function.** For a test function `φ` cuspidal at `w` and a proper
non-empty set `T` of coordinates there is a test function `ψ`, invariant under conjugation by
`GL_n(O_w)`, whose right translates by a finite family in the unipotent radical of `T` add up to
zero, and on which every conjugation-invariant linear form takes the same value as on `φ`. -/
private theorem exists_forall_conj_eq_and_finsum_eq_zero {F : Type*} [AddCommGroup F] [Module ℂ F]
    {φ : compactlySupported ℂ G_f ℂ} (hφ : IsCuspidalAt hw φ.val) {T : Set ι} (hT : T.Nonempty)
    (hT' : T ≠ Set.univ) (I : compactlySupported ℂ G_f ℂ →ₗ[ℂ] F)
    (hI : ∀ g f, I (compactlySupportedRep ℂ (ConjAct G_f) G_f ℂ (ConjAct.toConjAct (ι_w g)) f) =
      I f) :
    ∃ (ψ : compactlySupported ℂ G_f ℂ)
      (n : Matrix ι ι (ResidueField (w.adicCompletionIntegers E)) →
        Multiplicative (Matrix ι ι (w.adicCompletion E))),
      (∀ k ∈ K_w, ∀ x, ψ.val (ι_w k * x * (ι_w k)⁻¹) = ψ.val x) ∧
      (∀ x, ∑ᶠ Z, ψ.val (x * ι_w ((isIdempotentElem_diagonal_indicator_one T).radicalHom (n Z))) =
        0) ∧ I ψ = I φ := by
  have : CompactSpace K_w := isCompact_iff_compactSpace.1 isCompact_integralSubgroup
  have hK : HasUnitProOrder ℂ K_w := hasUnitProOrder_of_algebra ℚ
  set σ := integralConjRep (ι := ι) hw
  -- Lift matrices over the residue field entrywise.
  let s (Z : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) :
      Matrix ι ι (w.adicCompletionIntegers E) := Z.map (Function.surjInv residue_surjective)
  have hs (Z) : (s Z).map (residue _) = Z := by
    ext i j
    exact Function.surjInv_eq residue_surjective _
  let n (Z : Matrix ι ι (ResidueField (w.adicCompletionIntegers E))) :
      Multiplicative (Matrix ι ι (w.adicCompletion E)) :=
    ofAdd ((s Z).map (w.adicCompletionIntegers E).subtype)
  have hn (Z) : GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype
      ((isIdempotentElem_diagonal_indicator_one T).radicalHom (ofAdd (s Z))) =
        (isIdempotentElem_diagonal_indicator_one T).radicalHom (n Z) := by
    rw [GeneralLinearGroup.map_radicalHom _ _ (isIdempotentElem_diagonal_indicator_one T)
      (by ext i j; by_cases hi : i ∈ T <;> simp [diagonal_apply, hi, apply_ite]),
      toAdd_ofAdd]
  refine ⟨σ.smoothAverage hK φ, n, fun k hk x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h := congrArg (fun f : compactlySupported ℂ G_f ℂ ↦ f.val (ι_w k * x * (ι_w k)⁻¹))
      (σ.apply_smoothAverage_apply hK ⟨k, hk⟩ φ)
    exact h.symm.trans ((integralConjRep_apply hw ⟨k, hk⟩ _ _).trans
      (congrArg _ (by simp [mul_assoc])))
  · -- The sum over `Z` is a linear form in `f` that kills every conjugate of `φ`.
    have := Fintype.ofFinite (Matrix ι ι (ResidueField (w.adicCompletionIntegers E)))
    let L : compactlySupported ℂ G_f ℂ →ₗ[ℂ] ℂ := ∑ Z,
      { toFun f := f.val (x * ι_w ((isIdempotentElem_diagonal_indicator_one T).radicalHom (n Z)))
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have hL (f : compactlySupported ℂ G_f ℂ) : L f = ∑ᶠ Z, f.val
        (x * ι_w ((isIdempotentElem_diagonal_indicator_one T).radicalHom (n Z))) := by
      rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
      -- The summands of `L` are defined as these evaluations.
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have h_zero (k : K_w) : L (σ k φ) = 0 := by
      obtain ⟨_, k, rfl⟩ := k
      rw [hL, ← hφ.finsum_radicalHom_mul_eq_zero hT hT' hs k
        ((ι_w (GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype k))⁻¹ * x)]
      refine finsum_congr fun Z ↦ ?_
      rw [integralConjRep_apply, map_mul (GeneralLinearGroup.map _), hn, map_mul (ι_w)]
      simp only [mul_assoc]
    rw [← hL, σ.map_smoothAverage_of_forall_apply_eq hK L fun k ↦ ?_]
    · simpa using h_zero 1
    · rw [h_zero, ← h_zero 1, map_one, one_apply_eq_self]
  · exact σ.map_smoothAverage_of_forall_apply_eq hK I fun k ↦ hI k φ

/-! ### The test function supported on `GL_n(O_w) N` -/

/-- For a compact open subset `V` of `GL_n(E_w)`, the function `(g, y) ↦ φ(ι_w(g) y ι_w(g)⁻¹)` on
`V × G_f`, extended by zero, is a test function. -/
private theorem exists_eq_indicator_of_isCompact {V : Set (GL ι (w.adicCompletion E))}
    (hV : IsOpen V) (hV' : IsCompact V) (φ : compactlySupported ℂ G_f ℂ) :
    ∃ Ψ : compactlySupported ℂ (GL ι (w.adicCompletion E) × G_f) ℂ, ∀ g y,
      Ψ.val (g, y) = V.indicator (fun g ↦ φ.val (ι_w g * y * (ι_w g)⁻¹)) g := by
  have := continuous_ofSplitPlace (ι := ι) hw
  let f : LocallyConstant (GL ι (w.adicCompletion E) × G_f) ℂ :=
    φ.val.comap ⟨fun z ↦ ι_w z.1 * z.2 * (ι_w z.1)⁻¹, by fun_prop⟩
  have hV_clopen : IsClopen (V ×ˢ (Set.univ : Set G_f)) :=
    ⟨hV'.isClosed.prod isClosed_univ, hV.prod isOpen_univ⟩
  have h_apply (g y) : f.indicator hV_clopen (g, y) =
      V.indicator (fun g ↦ φ.val (ι_w g * y * (ι_w g)⁻¹)) g := by
    classical
    simp [f, LocallyConstant.indicator_apply, Set.indicator_apply]
  have h_shear : Continuous fun z : GL ι (w.adicCompletion E) × G_f ↦
      (z.1, (ι_w z.1)⁻¹ * z.2 * ι_w z.1) := by fun_prop
  refine ⟨⟨f.indicator hV_clopen, mem_compactlySupported.2 (.of_support_subset_isCompact
    ((hV'.prod (mem_compactlySupported.1 φ.property).isCompact).image h_shear) ?_)⟩, h_apply⟩
  rintro ⟨g, y⟩ hz
  rw [Function.mem_support, h_apply, Set.indicator_apply_ne_zero] at hz
  exact ⟨(g, ι_w g * y * (ι_w g)⁻¹), ⟨hz.1, subset_tsupport _ hz.2⟩, by simp [mul_assoc]⟩

variable {ε : Matrix ι ι (w.adicCompletion E)} (hε : IsIdempotentElem ε)

/-- The set `GL_n(O_w) N`, for `N` the unipotent radical of `ε`. -/
local notation "KN" => (K_w : Set (GL ι (adicCompletion E w))) *
    ((MonoidHom.range (IsIdempotentElem.radicalHom hε) : Subgroup (GL ι (adicCompletion E w))) :
      Set (GL ι (adicCompletion E w)))

/-- Let `φ` be a test function invariant under conjugation by `GL_n(O_w)`. Some test function `Ψ` on
`GL_n(E_w) × G_f` satisfies, for every `y` with `p(y_w) = ε`, that `Ψ(g, y) = φ(ι_w(g) y ι_w(g)⁻¹)`
for `g ∈ GL_n(O_w) N` and `Ψ(g, y) = 0` for other `g`. Although `GL_n(O_w) N` is not compact, only
a compact part of it matters, since `ι_w(u) y ι_w(u)⁻¹` determines `u ∈ N`. -/
private theorem exists_eq_indicator_mul_range_radicalHom (p : (w.adicCompletion E)[X])
    {φ : compactlySupported ℂ G_f ℂ}
    (h_inv : ∀ k ∈ K_w, ∀ x, φ.val (ι_w k * x * (ι_w k)⁻¹) = φ.val x) :
    ∃ Ψ : compactlySupported ℂ (GL ι (w.adicCompletion E) × G_f) ℂ, ∀ y,
      aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p = ε → ∀ g,
        Ψ.val (g, y) = (KN).indicator (fun g ↦ φ.val (ι_w g * y * (ι_w g)⁻¹)) g := by
  -- `ρ x` is the element `u ∈ N` with `x = u y u⁻¹`.
  let ρ (x : G_f) : GL ι (w.adicCompletion E) := hε.radicalHom
    (ofAdd (ε - aeval (proj E ι w x : Matrix ι ι (w.adicCompletion E)) p))
  have hρ : Continuous ρ := hε.continuous_radicalHom.comp (continuous_ofAdd.comp
    (continuous_const.sub (p.continuous_aeval.comp
      (Units.continuous_val.comp (continuous_proj w)))))
  let V : Set (GL ι (w.adicCompletion E)) := (K_w : Set _) * ρ '' tsupport φ.val
  have hV : V ⊆ KN := Set.mul_subset_mul_left (Set.image_subset_iff.2 fun x _ ↦ ⟨_, rfl⟩)
  obtain ⟨Ψ, hΨ⟩ := exists_eq_indicator_of_isCompact hw (V := V) isOpen_integralSubgroup.mul_right
    (isCompact_integralSubgroup.mul
      ((mem_compactlySupported.1 φ.property).isCompact.image hρ)) φ
  refine ⟨Ψ, fun y hy g ↦ ?_⟩
  rw [hΨ]
  by_cases hg : g ∈ KN
  · rw [Set.indicator_of_mem hg]
    by_cases h_zero : φ.val (ι_w g * y * (ι_w g)⁻¹) = 0
    · classical simp only [Set.indicator_apply, h_zero, ite_self]
    refine Set.indicator_of_mem ?_ _
    obtain ⟨k, hk, u, hu, rfl⟩ := hg
    refine Set.mul_mem_mul hk ⟨ι_w u * y * (ι_w u)⁻¹, subset_tsupport _ ?_,
      hε.radicalHom_sub_eq_of_semiconjBy hu
        (hy ▸ semiconjBy_aeval_proj_ofSplitPlace_mul_mul_inv hw u y p)⟩
    rw [Function.mem_support, ← h_inv k hk]
    simpa [mul_assoc] using h_zero
  · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem fun h ↦ hg (hV h)]

/-! ### The fibre integral -/

section FiberIntegral

variable [MeasurableSpace (GL ι (w.adicCompletion E))] [BorelSpace (GL ι (w.adicCompletion E))]
  {T : Set ι}

/-- The group of units commuting with the coordinate projector of `T`. -/
local notation "H_T" => Submonoid.units (Submonoid.centralizer
  {(diagonal (Set.indicator T 1) : Matrix ι ι (adicCompletion E w))})

/-- If `Ψ(g, y)` is `φ(ι_w(g) y ι_w(g)⁻¹)` for `g ∈ GL_n(O_w) N` and `0` for other `g`, whenever
`p(y_w)` is the coordinate projector of `T`, then the fibre integral of `Ψ` over the block diagonal
group is `φ` times the volume of the integral block diagonal matrices. -/
private theorem fiberIntegral_eq_measureReal_smul {p : (w.adicCompletion E)[X]}
    (μ : Measure H_T) [μ.IsMulLeftInvariant] {φ : G_f → ℂ}
    {Ψ : GL ι (w.adicCompletion E) × G_f → ℂ}
    (hΨ : ∀ y, aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p =
        diagonal (T.indicator 1) → ∀ g, Ψ (g, y) =
      ((K_w : Set (GL ι (w.adicCompletion E))) *
        ((isIdempotentElem_diagonal_indicator_one (A := w.adicCompletion E) T).radicalHom.range :
          Set (GL ι (w.adicCompletion E)))).indicator
            (fun g ↦ φ (ι_w g * y * (ι_w g)⁻¹)) g)
    {y : G_f} (hy : aeval (proj E ι w y : Matrix ι ι (w.adicCompletion E)) p =
      diagonal (T.indicator 1)) (g : GL ι (w.adicCompletion E)) :
    fiberIntegral (ι_w) μ Ψ g y =
      μ.real ((K_w).subgroupOf H_T : Set H_T) • φ (ι_w g * y * (ι_w g)⁻¹) := by
  classical
  have hp := isIdempotentElem_diagonal_indicator_one (A := w.adicCompletion E) T
  obtain ⟨h₀, hh₀, hg⟩ :=
    (w.adicCompletionIntegers E).isValuationPair_toSubring.exists_mul_mem_mul_range_radicalHom T g
  have h_int : (diagonal (T.indicator 1) : Matrix ι ι (w.adicCompletion E)) ∈
      (w.adicCompletionIntegers E).toSubring.matrix := fun i j ↦ by
    rw [diagonal_apply]
    split_ifs
    · by_cases hi : i ∈ T <;> simp [hi]
    · exact zero_mem _
  rw [fiberIntegral_apply, ← integral_mul_left_eq_self _ (⟨h₀, hh₀⟩ : H_T),
    ← integral_indicator_const _ (Subgroup.subgroupOf_isOpen _ _
      isOpen_integralSubgroup).measurableSet]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  -- The conjugate of `y` by the block diagonal `h₀ h` still has the projector of `T` as `p`-value.
  have h_mem (h : H_T) : aeval (proj E ι w ((ι_w h)⁻¹ * y * ι_w h) :
      Matrix ι ι (w.adicCompletion E)) p = diagonal (T.indicator 1) := by
    have h₁ := semiconjBy_aeval_proj_ofSplitPlace_mul_mul_inv hw (h : GL ι _)⁻¹ y p
    have h₂ := Submonoid.mem_units_centralizer_singleton_iff.1 (inv_mem h.property)
    rw [hy, SemiconjBy, h₂.eq] at h₁
    simpa using ((Units.mul_left_inj _).1 h₁).symm
  have h_iff := hp.mul_mem_mul_range_radicalHom_iff h_int hg h.property
  simp only [hΨ _ (h_mem _), Set.indicator_apply]
  refine if_congr ?_ ?_ rfl
  · rw [Subgroup.coe_mul, ← mul_assoc]
    exact h_iff
  · simp [mul_assoc]

omit [IsCMField E] [BorelSpace (GL ι (w.adicCompletion E))] in
/-- The integral points of a closed subgroup of `GL_n(E_w)` have non-zero finite Haar measure. -/
private theorem measureReal_subgroupOf_ne_zero {H : Subgroup (GL ι (w.adicCompletion E))}
    (hH : IsClosed (H : Set (GL ι (w.adicCompletion E)))) (μ : Measure H) [μ.IsHaarMeasure] :
    μ.real ((K_w).subgroupOf H : Set H) ≠ 0 := by
  have h_compact : IsCompact ((K_w).subgroupOf H : Set H) :=
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSubgroup
  rw [measureReal_ne_zero_iff h_compact.measure_ne_top]
  exact (Subgroup.subgroupOf_isOpen _ _ isOpen_integralSubgroup).measure_ne_zero μ ⟨1, one_mem _⟩

end FiberIntegral

/-! ### The vanishing theorem -/

/-- If some matrix has characteristic polynomial `A * B` with `A`, `B` non-units, some set of
`deg A` coordinates is neither empty nor everything. -/
private theorem exists_rank_diagonal_indicator_eq_natDegree {k : Type*} [Field k] {A B : k[X]}
    (hA : ¬IsUnit A) (hB : ¬IsUnit B) {M : Matrix ι ι k} (hM : M.charpoly = A * B) :
    ∃ T : Set ι, T.Nonempty ∧ T ≠ Set.univ ∧
      (diagonal (T.indicator 1) : Matrix ι ι k).rank = A.natDegree := by
  classical
  have h_ne : A * B ≠ 0 := hM ▸ M.charpoly_monic.ne_zero
  have h_card : A.natDegree + B.natDegree = Fintype.card ι := by
    rw [← natDegree_mul (left_ne_zero_of_mul h_ne) (right_ne_zero_of_mul h_ne), ← hM,
      charpoly_natDegree_eq_dim]
  have hA' : 0 < A.natDegree := natDegree_pos_iff_degree_pos.2
    (degree_pos_of_ne_zero_of_nonunit (left_ne_zero_of_mul h_ne) hA)
  have hB' : 0 < B.natDegree := natDegree_pos_iff_degree_pos.2
    (degree_pos_of_ne_zero_of_nonunit (right_ne_zero_of_mul h_ne) hB)
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := A.natDegree) (by rw [Finset.card_univ]; lia)
  refine ⟨T, Finset.coe_nonempty.2 (Finset.card_pos.1 (hT ▸ hA')), fun h ↦ ?_, ?_⟩
  · rw [Finset.coe_eq_univ] at h
    rw [h, Finset.card_univ] at hT
    lia
  · rw [rank_diagonal, ← hT, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)

/-- **Coprime factors.** Let `w` be a split place of `E` and let `A`, `B` be coprime non-units of
`E_w[X]`. Let `I` be a linear map on the test functions on `G_f` that is invariant under
conjugation by `ι_w(GL_n(E_w))` and vanishes on every test function that is zero at all `y` for
which `y_w` has characteristic polynomial `A * B`. Then `I` vanishes on every test function that is
cuspidal at `w`. -/
theorem map_eq_zero_of_isCuspidalAt_of_isCoprime {F : Type*} [AddCommGroup F] [Module ℂ F]
    {A B : (w.adicCompletion E)[X]} (hAB : IsCoprime A B) (hA : ¬IsUnit A) (hB : ¬IsUnit B)
    (I : compactlySupported ℂ G_f ℂ →ₗ[ℂ] F)
    (hI : ∀ g f, I (compactlySupportedRep ℂ (ConjAct G_f) G_f ℂ (ConjAct.toConjAct (ι_w g)) f) =
      I f)
    (hI_supp : ∀ f : compactlySupported ℂ G_f ℂ,
      (∀ y, (proj E ι w y : Matrix ι ι (w.adicCompletion E)).charpoly = A * B → f.val y = 0) →
        I f = 0)
    {φ : compactlySupported ℂ G_f ℂ} (hφ : IsCuspidalAt hw φ.val) : I φ = 0 := by
  obtain ⟨u, v, huv⟩ := hAB
  obtain h_empty | ⟨y₀, hy₀⟩ := (charpolyLocus E ι w (A * B)).eq_empty_or_nonempty
  · exact hI_supp φ fun y hy ↦ (h_empty.le (mem_charpolyLocus.2 hy)).elim
  obtain ⟨T, hT, hT', h_rank⟩ :=
    exists_rank_diagonal_indicator_eq_natDegree hA hB (mem_charpolyLocus.1 hy₀)
  have hp := isIdempotentElem_diagonal_indicator_one (A := w.adicCompletion E) T
  obtain ⟨ψ, n, h_inv, h_sum, h_eq⟩ :=
    exists_forall_conj_eq_and_finsum_eq_zero hw hφ hT hT' I hI
  obtain ⟨Ψ, hΨ⟩ := exists_eq_indicator_mul_range_radicalHom hw hp (v * B) h_inv
  let : MeasurableSpace (GL ι (w.adicCompletion E)) := borel _
  have : BorelSpace (GL ι (w.adicCompletion E)) := ⟨rfl⟩
  set H : Subgroup (GL ι (w.adicCompletion E)) :=
    (Submonoid.centralizer {(diagonal (T.indicator 1) : Matrix ι ι (w.adicCompletion E))}).units
  have hH : IsClosed (H : Set (GL ι (w.adicCompletion E))) := by
    convert (Set.isClosed_centralizer
      {(diagonal (T.indicator 1) : Matrix ι ι (w.adicCompletion E))}).preimage
        Units.continuous_val using 1
    ext g
    rw [SetLike.mem_coe, Submonoid.mem_units_centralizer_singleton_iff, Set.mem_preimage,
      Set.mem_centralizer_iff]
    exact ⟨fun h m hm ↦ hm ▸ h.eq.symm, fun h ↦ (h _ rfl).symm⟩
  -- `GL_n(E_w)` is second countable, so its Haar measure is inner regular.
  have : SecondCountableTopology (Matrix ι ι (w.adicCompletion E)) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → w.adicCompletion E))
  have : SecondCountableTopology (Matrix ι ι (w.adicCompletion E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GL ι (w.adicCompletion E)) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let μ : Measure H := Measure.haar
  have h_vol := measureReal_subgroupOf_ne_zero hH μ
  -- A non-zero multiple of `ψ` is the fibre integral of `Ψ`, whose integrals over `g` vanish.
  have h_zero := (isSlice_blockLocus hw huv hp h_rank)
    |>.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral (continuous_ofSplitPlace hw) hH
      (Measure.haar : Measure (GL ι (w.adicCompletion E))) μ I hI
      (fun f hf ↦ hI_supp f fun y hy ↦ hf y (mem_charpolyLocus.2 hy)) Ψ
      (fun y hy ↦ by
        simp only [hΨ y (mem_blockLocus.1 hy).2]
        exact integral_indicator_mul_range_radicalHom_eq_zero hw hp _ h_inv h_sum
          (mem_blockLocus.1 hy).2)
      ((μ.real ((K_w).subgroupOf H : Set H) : ℂ) • ψ)
      (fun g y hy ↦ by
        rw [fiberIntegral_eq_measureReal_smul hw μ hΨ (mem_blockLocus.1 hy).2 g]
        rw [Submodule.coe_smul, _root_.smul_apply, Complex.coe_smul])
  rw [map_smul, h_eq] at h_zero
  exact (smul_eq_zero.1 h_zero).resolve_left (Complex.ofReal_ne_zero.2 h_vol)

end finiteAdelicUnitaryGroup

end TauCeti
