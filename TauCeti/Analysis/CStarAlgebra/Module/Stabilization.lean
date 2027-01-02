/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Standard
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.DenseRange
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Prod.Map
import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum.Desc
import TauCeti.Topology.Algebra.Module.Span

/-!
# Kasparov's stabilization theorem

Let `A` be a C⋆-algebra, with no unit, separability or σ-unitality assumed, and let `E` be a
countably generated right Hilbert `A`-module. **Kasparov's stabilization theorem**
(`CStarModule.IsCountablyGenerated.nonempty_unitary_prod_standardModule`) states that
`E ⊕ H_A ≅ H_A`, where `H_A = ℓ²(ℕ, A)` is the standard module `TauCeti.standardModule A`.

## The proof

The argument is that of Mingo and Phillips, as presented by Lance (Theorem 6.2). Let `y : ℕ → E` be
a sequence of generators in which every generator occurs infinitely often. For the positive
weights `w n = 2⁻ⁿ (‖y n‖ + 1)⁻¹`, small enough that the components have norm at most `2⁻ⁿ`,
`T a = ∑ n, w n • (y n (a n), (1 / 2) ^ n • single n (a n))`
is an adjointable map `H_A → E ⊕ H_A`.

* `T` has dense range. Its range contains `(y n a, (1 / 2) ^ n • single n a)` for every `n` and
  `a : A`. Letting `n` run through the infinitely many occurrences of a generator `x`, the closure
  contains `(x a, 0)`; hence it contains `E ⊕ 0`, then every `(0, single n a)`, and so `0 ⊕ H_A`.
* `T*` has dense range, since `T* (0, single n a)` is a positive multiple of `single n a`.

The unitary is then the one given by the polar decomposition
(`TauCeti.AdjointableMap.polarUnitary`). The coordinates of `T` are coefficients of `A` itself, not
of a unitization, so that no separate nonunital argument is needed.

## Complemented submodules of the standard module

It follows that `E` embeds in `H_A` by an adjointable isometry, whose range is orthogonally
complemented (`CStarModule.IsCountablyGenerated.exists_adjoint_comp_self_eq_id_standardModule`,
`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id`).
When `A` is σ-unital this property characterizes the countably generated modules
(`CStarModule.isCountablyGenerated_iff_exists_adjoint_comp_self_eq_id_standardModule`), and every
orthogonally complemented submodule of `H_A` is then countably generated
(`TauCeti.standardModule.isCountablyGenerated_of_isOrthogonallyComplemented`). The
σ-unitality hypothesis cannot be dropped: for `A` not σ-unital, `H_A` is a complemented submodule of
itself that is not countably generated (`TauCeti.standardModule.isCountablyGenerated_iff`).

For `E = A^n` a unitary `A^n ⊕ H_A ≅ H_A` is the explicit shift
`TauCeti.standardModule.shiftUnitary`.

## Main declarations

* `CStarModule.IsCountablyGenerated.nonempty_unitary_prod_standardModule`: Kasparov's stabilization
  theorem.
* `CStarModule.IsCountablyGenerated.exists_adjoint_comp_self_eq_id_standardModule`: a countably
  generated module embeds in `H_A` by an adjointable isometry.
* `CStarModule.IsCountablyGenerated.exists_adjoint_comp_self_eq_id_comp_eq_inl`: the relative form.
  An adjointable isometry `E → F` whose range has a complete, countably generated orthogonal
  complement extends the inclusion of `E` in `E ⊕ H_A` to an adjointable isometry `F → E ⊕ H_A`.
* `CStarModule.isCountablyGenerated_iff_exists_adjoint_comp_self_eq_id_standardModule`: the
  characterization of countably generated modules over a σ-unital C⋆-algebra.

## References

* G. G. Kasparov, *Hilbert C⋆-modules: theorems of Stinespring and Voiculescu*, J. Operator
  Theory 4 (1980), 133–150.
* J. A. Mingo and W. J. Phillips, *Equivariant triviality theorems for Hilbert C⋆-modules*,
  Proc. Amer. Math. Soc. 91 (1984), 225–230.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Theorem 6.2.
* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Theorem 5.49 and Proposition 5.50.
-/

public section

open MulOpposite Filter Topology WithCStarModule
open scoped WithCStarModule

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### The stabilizing map -/

section StabilizingMap

/-- The weights of the stabilizing map. -/
private noncomputable def weight {E : Type*} [Norm E] (y : ℕ → E) (n : ℕ) : ℝ :=
  (1 / 2) ^ n * (‖y n‖ + 1)⁻¹

private theorem weight_pos {E : Type*} [NormedAddCommGroup E] (y : ℕ → E) (n : ℕ) :
    0 < weight y n := by
  unfold weight
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

/-- The `n`-th component `a ↦ w n • (y n a, (1 / 2) ^ n • single n a)` of the stabilizing map. -/
private noncomputable def component (y : ℕ → E) (n : ℕ) :
    AdjointableMap Aᵐᵒᵖ A C⋆ᵐᵒᵈ(Aᵐᵒᵖ, E × standardModule A) :=
  (weight y n : ℂ) • ((AdjointableMap.inl Aᵐᵒᵖ E (standardModule A)).comp
      (AdjointableMap.toSpanSingleton A (y n)) +
    ((1 / 2 : ℂ) ^ n) • (AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)).comp
      (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n))

private theorem component_apply (y : ℕ → E) (n : ℕ) (a : A) :
    component y n a = (weight y n : ℂ) •
      (AdjointableMap.inl Aᵐᵒᵖ E (standardModule A) (op a • y n) +
        ((1 / 2 : ℂ) ^ n) • AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)
          (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n a)) := by
  simp only [component, _root_.smul_apply, _root_.add_apply, AdjointableMap.comp_apply,
    AdjointableMap.toSpanSingleton_apply]

private theorem norm_component_le (y : ℕ → E) (n : ℕ) :
    ‖component (A := A) y n‖ ≤ (1 / 2) ^ n := by
  refine AdjointableMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
  have hw : ‖(weight y n : ℂ)‖ = weight y n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_pos y n).le]
  have hp : ‖(1 / 2 : ℂ) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  rw [component_apply, norm_smul, hw]
  calc weight y n * _ ≤ weight y n * (‖y n‖ * ‖a‖ + 1 * ‖a‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (weight_pos y n).le
        rw [norm_smul, AdjointableMap.norm_inl, AdjointableMap.norm_inr, hilbertSum.norm_single]
        gcongr
        exact CStarModule.norm_op_smul_le a (y n)
    _ = (1 / 2) ^ n * ‖a‖ := by
        unfold weight
        field_simp

private theorem summable_norm_component (y : ℕ → E) :
    Summable fun n ↦ ‖component (A := A) y n‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_component_le y) summable_geometric_two

variable [CompleteSpace E]

private theorem denseRange_adjoint_desc_component (y : ℕ → E) :
    DenseRange (hilbertSum.desc (component (A := A) y)).adjoint := by
  have hT := summable_norm_component (A := A) y
  refine DenseRange.of_forall_isClosed_submodule_eq_top fun N hNc hmem ↦
    hilbertSum.eq_top_of_isClosed_of_single_mem hNc fun n a ↦ ?_
  have hc : (weight y n : ℂ) * (1 / 2) ^ n ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (weight_pos y n).ne') (by simp)
  -- `T* (0, single n a) = w n * (1 / 2) ^ n • single n a`
  have key : (hilbertSum.desc (component (A := A) y)).adjoint
      (AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)
        (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n a)) =
      ((weight y n : ℂ) * (1 / 2) ^ n) • hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n a := by
    ext i
    rw [hilbertSum.adjoint_desc_apply hT]
    rcases eq_or_ne i n with rfl | hi
    · simp [component, smul_smul]
    · simp [component, Pi.single_eq_of_ne hi]
  rw [← Submodule.smul_mem_iff _ hc, ← key]
  exact hmem _

private theorem denseRange_desc_component {x : ℕ → E}
    (hx : Dense (Submodule.span ℂ {z | ∃ (a : Aᵐᵒᵖ) (n : ℕ), a • x n = z} : Set E)) :
    DenseRange (hilbertSum.desc (component (A := A) fun n ↦ x n.unpair.1)) := by
  set y : ℕ → E := fun n ↦ x n.unpair.1 with hy
  have hT := summable_norm_component (A := A) y
  refine DenseRange.of_forall_isClosed_submodule_eq_top fun N hNc hrange ↦ ?_
  -- the unweighted components lie in the range
  have hmem (n : ℕ) (a : A) : AdjointableMap.inl Aᵐᵒᵖ E (standardModule A) (op a • y n) +
      ((1 / 2 : ℂ) ^ n) • AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)
        (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) n a) ∈ N := by
    rw [← Submodule.smul_mem_iff _ (Complex.ofReal_ne_zero.mpr (weight_pos y n).ne'),
      ← component_apply, ← hilbertSum.desc_single_apply hT]
    exact hrange _
  -- the generators lie in the closure of the range, since each occurs infinitely often
  have hgen (k : ℕ) (a : A) : AdjointableMap.inl Aᵐᵒᵖ E (standardModule A) (op a • x k) ∈ N := by
    have hlim : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℂ) ^ Nat.pair k m) •
        AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)
          (hilbertSum.single Aᵐᵒᵖ (fun _ : ℕ ↦ A) (Nat.pair k m) a)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun m ↦ (1 / 2 : ℝ) ^ m * ‖a‖) (fun m ↦ ?_) ?_
      · rw [norm_smul, AdjointableMap.norm_inr, hilbertSum.norm_single, norm_pow]
        gcongr
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.right_le_pair k m)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const ‖a‖
    refine hNc.mem_of_tendsto (by simpa using tendsto_const_nhds.add hlim)
      (Eventually.of_forall fun m ↦ ?_)
    simpa [hy] using hmem (Nat.pair k m) a
  have hinl (e : E) : AdjointableMap.inl Aᵐᵒᵖ E (standardModule A) e ∈ N :=
    (AdjointableMap.inl Aᵐᵒᵖ E (standardModule A)).continuous.apply_mem_of_dense_span
      hx hNc (fun _ ⟨a, k, hz⟩ ↦ hz ▸ hgen k a.unop) e
  have hinr : N.comap
      (AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)).toContinuousLinearMap.toLinearMap = ⊤ := by
    refine hilbertSum.eq_top_of_isClosed_of_single_mem
      (hNc.preimage (AdjointableMap.inr Aᵐᵒᵖ E (standardModule A)).continuous) fun n a ↦ ?_
    have h := N.sub_mem (hmem n a) (hinl (op a • y n))
    rwa [add_sub_cancel_left, Submodule.smul_mem_iff _ (by simp)] at h
  -- every `z = (z.1, 0) + (0, z.2)` lies in `N`
  exact Submodule.eq_top_iff'.mpr fun z ↦ AdjointableMap.inl_fst_add_inr_snd (A := Aᵐᵒᵖ) z ▸
    N.add_mem (hinl z.1) (Submodule.eq_top_iff'.mp hinr z.2)

end StabilizingMap

/-! ### The stabilization theorem -/

/-- **Kasparov's stabilization theorem.** For every C⋆-algebra `A` and every countably generated
right Hilbert `A`-module `E`, the direct sum `E ⊕ H_A` with the standard module `H_A = ℓ²(ℕ, A)` is
unitarily isomorphic to `H_A`. -/
theorem _root_.CStarModule.IsCountablyGenerated.nonempty_unitary_prod_standardModule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] [CompleteSpace E]
    (h : CStarModule.IsCountablyGenerated Aᵐᵒᵖ E) :
    Nonempty (CStarModuleUnitary Aᵐᵒᵖ C⋆ᵐᵒᵈ(Aᵐᵒᵖ, E × standardModule A) (standardModule A)) := by
  obtain ⟨x, hx⟩ := CStarModule.isCountablyGenerated_iff_exists_seq.mp h
  exact ⟨(AdjointableMap.polarUnitary _ (denseRange_desc_component hx)
    (denseRange_adjoint_desc_component _)).symm⟩

/-! ### Complemented submodules of the standard module -/

/-- A countably generated right Hilbert `A`-module `E` embeds into the standard module by an
adjointable isometry. The range of the isometry is orthogonally complemented in `H_A`, by
`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id`. -/
theorem _root_.CStarModule.IsCountablyGenerated.exists_adjoint_comp_self_eq_id_standardModule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [CompleteSpace E] (h : CStarModule.IsCountablyGenerated Aᵐᵒᵖ E) :
    ∃ V : AdjointableMap Aᵐᵒᵖ E (standardModule A), V.adjoint.comp V = .id Aᵐᵒᵖ E := by
  obtain ⟨U⟩ := h.nonempty_unitary_prod_standardModule
  refine ⟨U.toAdjointableMap.comp (AdjointableMap.inl Aᵐᵒᵖ E (standardModule A)), ?_⟩
  ext x
  simp

/-- **Relative form of the stabilization theorem.** Let `V : E → F` be an adjointable isometry of
right Hilbert `A`-modules whose range has a complete, countably generated orthogonal complement, for
instance with `F` complete and countably generated. Then there is an adjointable isometry
`S : F → E ⊕ H_A` such that `S ∘ V` is the inclusion of the first summand. So `F` embeds in
`E ⊕ H_A` as a complemented submodule in which `E` keeps its place. -/
theorem _root_.CStarModule.IsCountablyGenerated.exists_adjoint_comp_self_eq_id_comp_eq_inl
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Aᵐᵒᵖ F] [CStarModule Aᵐᵒᵖ F]
    {V : AdjointableMap Aᵐᵒᵖ E F} [CompleteSpace V.rangeSubmodule.orthogonal]
    (h : CStarModule.IsCountablyGenerated Aᵐᵒᵖ V.rangeSubmodule.orthogonal)
    (hV : V.adjoint.comp V = .id Aᵐᵒᵖ E) :
    ∃ S : AdjointableMap Aᵐᵒᵖ F C⋆ᵐᵒᵈ(Aᵐᵒᵖ, E × standardModule A),
      S.adjoint.comp S = .id Aᵐᵒᵖ F ∧
        S.comp V = AdjointableMap.inl Aᵐᵒᵖ E (standardModule A) := by
  -- Split `F` as `(V E)ᗮ ⊕ E` and embed the first summand in `H_A`.
  let U := AdjointableMap.orthogonalRangeProdUnitary hV
  obtain ⟨J, hJ⟩ := h.exists_adjoint_comp_self_eq_id_standardModule
  refine ⟨(CStarModuleUnitary.prodComm _ _ _).toAdjointableMap.comp
    ((AdjointableMap.prodMap J (.id Aᵐᵒᵖ E)).comp U.symm.toAdjointableMap), ?_, ?_⟩
  · ext y
    apply U.symm.injective
    exact (equiv _ _).injective <| Prod.ext
      (by simp [AdjointableMap.adjoint_apply_apply_of_adjoint_comp_self_eq_id hJ]) (by simp)
  · ext x
    have hx : U.symm (V x) = AdjointableMap.inr _ _ _ x :=
      (CStarModuleUnitary.symm_apply_eq _).mpr (by simp [U])
    exact (equiv _ _).injective <| Prod.ext (by simp [hx]) (by simp [hx])

/-- Over a σ-unital C⋆-algebra `A`, a right Hilbert `A`-module is countably generated if and only if
it embeds into the standard module `H_A` by an adjointable isometry. The range of such an isometry
is orthogonally complemented, by
`TauCeti.AdjointableMap.isOrthogonallyComplemented_rangeSubmodule_of_adjoint_comp_self_eq_id`. -/
theorem _root_.CStarModule.isCountablyGenerated_iff_exists_adjoint_comp_self_eq_id_standardModule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]
    [CompleteSpace E] (hA : ∃ a : A, CStarAlgebra.IsStrictlyPositive a) :
    CStarModule.IsCountablyGenerated Aᵐᵒᵖ E ↔
      ∃ V : AdjointableMap Aᵐᵒᵖ E (standardModule A), V.adjoint.comp V = .id Aᵐᵒᵖ E := by
  exact ⟨fun h ↦ h.exists_adjoint_comp_self_eq_id_standardModule, fun ⟨_, hV⟩ ↦
    (standardModule.isCountablyGenerated_iff.mpr hA).of_adjoint_comp_self_eq_id hV⟩

end TauCeti
