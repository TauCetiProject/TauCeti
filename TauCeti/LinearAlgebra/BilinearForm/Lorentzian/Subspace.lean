/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone
import TauCeti.LinearAlgebra.BilinearForm.Null.Hyperplane
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The causal type of a subspace for a Lorentzian form

Let `b` be a Lorentzian form on `V` and `W` a subspace. Exactly one of the following holds:

* `W` is *spacelike*: every vector of `W` is spacelike, so `b` is positive definite on `W`;
* `W` is *timelike*: `W` contains a timelike vector; equivalently, the restriction of `b` to `W` is
  again Lorentzian (nondegenerate of index one);
* `W` is *null*: the restriction of `b` to `W` is degenerate.

The first two cases are the nondegenerate restrictions. In the null case `b` is positive
semidefinite on `W`, the radical `W ⊓ W^⊥` of the restriction is a line spanned by a null vector,
and the null vectors of `W` are exactly the nonzero vectors of this line. For every subspace, the
radical of the restriction has dimension at most one. A subspace is null
exactly when it contains a null vector and no timelike vector. The orthogonal complement exchanges
the first two types and preserves the third: `W` is timelike exactly when `W^⊥` is spacelike, and
null exactly when `W^⊥` is (`LinearMap.BilinForm.restrict_orthogonal_nondegenerate_iff`).

For a covector `ξ`, write `ξ^♯ = (b.toDual _).symm ξ`, so that `ker ξ = (ℝ ξ^♯)^⊥`. The hyperplane
`ker ξ` is spacelike exactly when `ξ^♯` is timelike, and, for `ξ ≠ 0`, timelike exactly when
`ξ^♯` has positive square; it is null exactly when `ξ^♯` is null
(`LinearMap.BilinForm.restrict_ker_nondegenerate_iff`), and then its radical is the line
`ℝ ξ^♯` (`LinearMap.BilinForm.map_subtype_ker_restrict_ker_eq_span`). These classify the
hypersurfaces of a Lorentzian manifold by the causal type of their tangent spaces.

The basic tool is the description of the vectors orthogonal to a null vector `u`: such a vector
of nonpositive square is a multiple of `u`.

## Main results

* `LinearMap.BilinForm.IsLorentzian.mem_span_singleton_of_apply_eq_zero`: a vector orthogonal to a
  null vector `u` is spacelike or a multiple of `u`.
* `LinearMap.BilinForm.IsLorentzian.isLorentzian_restrict_iff`: the restriction to `W` is
  Lorentzian exactly when `W` contains a timelike vector.
* `LinearMap.BilinForm.IsLorentzian.restrict_nondegenerate_iff`: the restriction to `W` is
  nondegenerate exactly when `W` is spacelike or timelike.
* `LinearMap.BilinForm.IsLorentzian.not_restrict_nondegenerate_iff`: `W` is null exactly when it
  contains a null vector and no timelike vector.
* `LinearMap.BilinForm.IsLorentzian.isPosSemidef_restrict_of_not_nondegenerate`,
  `LinearMap.BilinForm.IsLorentzian.exists_isNull_and_inf_orthogonal_eq_span` and
  `LinearMap.BilinForm.IsLorentzian.isNull_iff_mem_span_singleton`: a null subspace is positive
  semidefinite, its radical is a null line, and its null vectors are the nonzero vectors of that
  line.
* `LinearMap.BilinForm.IsLorentzian.finrank_ker_restrict_le_one` and
  `LinearMap.BilinForm.IsLorentzian.finrank_ker_restrict_eq_one_of_not_nondegenerate`: the radical
  of every restriction has dimension at most one, and exactly one for a null subspace.
* `LinearMap.BilinForm.IsLorentzian.forall_isSpacelike_orthogonal_iff` and
  `LinearMap.BilinForm.IsLorentzian.exists_isTimelike_orthogonal_iff`: `W^⊥` is spacelike exactly
  when `W` is timelike, and timelike exactly when `W` is spacelike.
* `LinearMap.BilinForm.IsLorentzian.forall_isSpacelike_ker_iff` and
  `LinearMap.BilinForm.IsLorentzian.exists_isTimelike_ker_iff`: the hyperplane trichotomy.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapter 5, the section on causal
  character.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3.
-/

public section

namespace LinearMap.BilinForm.IsLorentzian

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}
  {W : Submodule ℝ V} {u w : V}

/-- **Vectors orthogonal to a null vector.** For a Lorentzian form, a vector `w` orthogonal to a
null vector `u` with `b w w ≤ 0` is a multiple of `u`. So the vectors orthogonal to `u` are the
multiples of `u` and spacelike vectors. -/
theorem mem_span_singleton_of_apply_eq_zero (hb : b.IsLorentzian) (hu : b.IsNull u)
    (huw : b u w = 0) (hw : b w w ≤ 0) : w ∈ ℝ ∙ u := by
  obtain ⟨v, hv⟩ := hb.exists_apply_self_neg
  have hvu : b v u ≠ 0 := hb.apply_ne_zero (isTimelike_iff.mpr hv) hu.isCausal
  -- `w - (b v w / b v u) • u` is orthogonal to `v` and has nonpositive square, so it vanishes.
  have hz := hb.eq_zero_of_apply_eq_zero_of_apply_self_nonpos hv (w := w - (b v w / b v u) • u)
    (by simp [hvu]) (by simpa [(isNull_iff.mp hu).1, huw, hb.isSymm.eq w u] using hw)
  rw [sub_eq_zero] at hz
  exact hz ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-- **Timelike subspaces.** The restriction of a Lorentzian form to a subspace `W` is Lorentzian,
that is, nondegenerate of index one, exactly when `W` contains a timelike vector. -/
theorem isLorentzian_restrict_iff (hb : b.IsLorentzian) :
    (b.restrict W).IsLorentzian ↔ ∃ w ∈ W, b.IsTimelike w := by
  have := hb.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨w, hwW, hw⟩ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h.exists_apply_self_neg
    exact ⟨w, w.property, isTimelike_restrict.mp (isTimelike_iff.mpr hw)⟩
  · refine isLorentzian_iff_exists_apply_self_neg.mpr ⟨hb.isSymm.restrict W, ⟨w, hwW⟩,
      isTimelike_iff.mp (isTimelike_restrict.mpr hw), fun x hx hx0 ↦ ?_⟩
    exact hb.apply_self_pos_of_apply_eq_zero (isTimelike_iff.mp hw) hx (by simpa using hx0)

/-- **Nondegenerate subspaces.** The restriction of a Lorentzian form to a subspace `W` is
nondegenerate exactly when `W` is spacelike (all its vectors are spacelike) or timelike (it
contains a timelike vector). -/
theorem restrict_nondegenerate_iff (hb : b.IsLorentzian) :
    (b.restrict W).Nondegenerate ↔ (∀ w ∈ W, b.IsSpacelike w) ∨ ∃ w ∈ W, b.IsTimelike w := by
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hb.isSymm.isRefl, Submodule.disjoint_def]
  refine ⟨fun h ↦ or_iff_not_imp_right.mpr fun hT w hw ↦ ?_, ?_⟩
  · -- Without timelike vectors, `b` is positive semidefinite on `W`, so a vector of `W` of zero
    -- square lies in the radical `W ⊓ W^⊥`, which is zero.
    push Not at hT
    have hnn (x : V) (hx : x ∈ W) : 0 ≤ b x x := not_lt.mp (isTimelike_iff.not.mp (hT x hx))
    refine isSpacelike_iff.mpr ((hnn w hw).lt_or_eq.imp (fun h ↦ h) fun hww ↦ h w hw ?_)
    exact hb.isSymm.mem_orthogonal_of_apply_self_eq_zero hnn hw hww.symm
  · rintro (h | h) w hw hwo
    · exact (isSpacelike_iff.mp (h w hw)).resolve_left (by simp [show b w w = 0 from hwo w hw])
    · exact Submodule.disjoint_def.mp ((restrict_nondegenerate_iff_disjoint_orthogonal
        hb.isSymm.isRefl).mp (hb.isLorentzian_restrict_iff.mpr h).nondegenerate) w hw hwo

/-- A degenerate restriction of a Lorentzian form is positive semidefinite. -/
theorem isPosSemidef_restrict_of_not_nondegenerate
    (hb : b.IsLorentzian) (hW : ¬ (b.restrict W).Nondegenerate) :
    (b.restrict W).IsPosSemidef := by
  have := hb.finiteDimensional
  let rad : Submodule ℝ W := LinearMap.ker (b.restrict W)
  have hrad : rad ≠ ⊥ := mt nondegenerate_iff_ker_eq_bot.mpr hW
  have horth (z x : W) (hz : z ∈ rad) : b (z : V) (x : V) = 0 := by
    simpa only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hz) x
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad
  have hzV : (z : V) ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
  refine (isPosSemidef_iff_forall_nonneg _ (hb.isSymm.restrict W)).mpr fun x ↦ ?_
  have hzx : b (x : V) (z : V) = 0 := (hb.isSymm.eq _ _).trans (horth z x hz)
  rw [restrict_apply, LinearMap.domRestrict_apply]
  exact not_lt.mp fun hx ↦
    (hb.apply_self_pos_of_apply_eq_zero hx hzx hzV).ne' (horth z z hz)

/-- **Null subspaces.** The restriction of a Lorentzian form to a subspace `W` is degenerate exactly
when `W` contains a null vector and no timelike vector. -/
theorem not_restrict_nondegenerate_iff (hb : b.IsLorentzian) :
    ¬(b.restrict W).Nondegenerate ↔ (∃ w ∈ W, b.IsNull w) ∧ ∀ w ∈ W, ¬b.IsTimelike w := by
  refine ⟨fun hW ↦ ⟨?_, fun w hw ↦ isTimelike_iff.not.mpr <| not_lt.mpr <|
    (hb.isPosSemidef_restrict_of_not_nondegenerate hW).nonneg ⟨w, hw⟩⟩,
    fun ⟨⟨w, hwW, hw⟩, hT⟩ h ↦ ?_⟩
  · -- A nonzero vector of the radical `W ⊓ W^⊥` is null.
    rw [restrict_nondegenerate_iff_disjoint_orthogonal hb.isSymm.isRefl, Submodule.disjoint_def]
      at hW
    push Not at hW
    obtain ⟨w, hw, hwo, hw0⟩ := hW
    exact ⟨w, hw, isNull_iff.mpr ⟨hwo w hw, hw0⟩⟩
  · rcases hb.restrict_nondegenerate_iff.mp h with h | ⟨v, hv, hvT⟩
    · exact hw.not_isSpacelike (h w hwW)
    · exact hT v hv hvT

/-- In a subspace `W` to which the restriction of a Lorentzian form is degenerate, the null vectors
are the nonzero vectors of the radical `W ⊓ W^⊥`. -/
theorem isNull_iff_mem_orthogonal (hb : b.IsLorentzian) (hW : ¬(b.restrict W).Nondegenerate)
    (hw : w ∈ W) : b.IsNull w ↔ w ∈ b.orthogonal W ∧ w ≠ 0 :=
  ⟨fun h ↦ ⟨hb.isSymm.mem_orthogonal_of_apply_self_eq_zero
      (fun x hx ↦ (hb.isPosSemidef_restrict_of_not_nondegenerate hW).nonneg ⟨x, hx⟩) hw
      (isNull_iff.mp h).1,
      h.ne_zero⟩,
    fun h ↦ isNull_iff.mpr ⟨h.1 w hw, h.2⟩⟩

/-- In a subspace `W` to which the restriction of a Lorentzian form is degenerate, the null vectors
are the nonzero multiples of any one null vector `u` of `W`. -/
theorem isNull_iff_mem_span_singleton (hb : b.IsLorentzian) (hW : ¬(b.restrict W).Nondegenerate)
    (huW : u ∈ W) (hu : b.IsNull u) (hw : w ∈ W) : b.IsNull w ↔ w ∈ ℝ ∙ u ∧ w ≠ 0 := by
  refine ⟨fun h ↦ ⟨hb.mem_span_singleton_of_apply_eq_zero hu ?_ (isNull_iff.mp h).1.le,
    h.ne_zero⟩, fun ⟨h, hw0⟩ ↦ ?_⟩
  · exact ((hb.isNull_iff_mem_orthogonal hW hw).mp h).1 u huW
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact (isNull_smul_iff (left_ne_zero_of_smul hw0)).mpr hu

/-- **The radical of a null subspace is a null line.** If the restriction of a Lorentzian form to
`W` is degenerate, its radical `W ⊓ W^⊥` is the line spanned by a null vector. -/
theorem exists_isNull_and_inf_orthogonal_eq_span (hb : b.IsLorentzian)
    (hW : ¬(b.restrict W).Nondegenerate) : ∃ u, b.IsNull u ∧ W ⊓ b.orthogonal W = ℝ ∙ u := by
  obtain ⟨⟨u, huW, hu⟩, -⟩ := hb.not_restrict_nondegenerate_iff.mp hW
  have huo := ((hb.isNull_iff_mem_orthogonal hW huW).mp hu).1
  refine ⟨u, hu, le_antisymm (fun r hr ↦ ?_) ?_⟩
  · obtain ⟨hrW, hro⟩ := Submodule.mem_inf.mp hr
    exact hb.mem_span_singleton_of_apply_eq_zero hu (hro u huW) (hro r hrW).le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_inf.mpr ⟨huW, huo⟩)

/-- The radical of any restriction of a Lorentzian form has dimension at most one. -/
theorem finrank_ker_restrict_le_one (hb : b.IsLorentzian) (W : Submodule ℝ V) :
    Module.finrank ℝ (LinearMap.ker (b.restrict W)) ≤ 1 := by
  have := hb.finiteDimensional
  let rad : Submodule ℝ W := LinearMap.ker (b.restrict W)
  obtain ⟨t, ht⟩ := hb.exists_apply_self_neg
  -- Pairing with a timelike vector is injective on the radical.
  let f : rad →ₗ[ℝ] ℝ := ((b t).domRestrict W).domRestrict rad
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp <|
    LinearMap.ker_eq_bot'.mpr fun z hz ↦ by
      have htz : b t ((z : W) : V) = 0 := by
        simpa only [f, LinearMap.domRestrict_apply] using hz
      have hzz : b ((z : W) : V) ((z : W) : V) = 0 := by
        simpa only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun (LinearMap.mem_ker.mp z.property) (z : W)
      exact Subtype.ext <| Subtype.ext <|
        hb.eq_zero_of_apply_eq_zero_of_apply_self_nonpos ht htz hzz.le
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq (Module.finrank_self ℝ)

/-- A degenerate restriction of a Lorentzian form has a one-dimensional radical. -/
theorem finrank_ker_restrict_eq_one_of_not_nondegenerate
    (hb : b.IsLorentzian) (hW : ¬ (b.restrict W).Nondegenerate) :
    Module.finrank ℝ (LinearMap.ker (b.restrict W)) = 1 := by
  have := hb.finiteDimensional
  have hrad : LinearMap.ker (b.restrict W) ≠ ⊥ := mt nondegenerate_iff_ker_eq_bot.mpr hW
  have hle := finrank_ker_restrict_le_one hb W
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (b.restrict W)) :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hrad)
  exact le_antisymm hle hpos

/-- **The orthogonal complement of a timelike subspace is spacelike.** For a Lorentzian form, all
vectors of `W^⊥` are spacelike exactly when `W` contains a timelike vector. -/
theorem forall_isSpacelike_orthogonal_iff (hb : b.IsLorentzian) :
    (∀ w ∈ b.orthogonal W, b.IsSpacelike w) ↔ ∃ w ∈ W, b.IsTimelike w := by
  have := hb.finiteDimensional
  refine ⟨fun h ↦ ?_, fun ⟨v, hvW, hv⟩ w hw ↦ ?_⟩
  · -- `W^⊥` is nondegenerate, so `V = W^⊥ ⊕ W`; the `W`-component `c` of a timelike vector
    -- `a + c` satisfies `b c c = b (a + c) (a + c) - b a a < 0`.
    have hc := isCompl_orthogonal_of_restrict_nondegenerate hb.isSymm.isRefl
      (hb.restrict_nondegenerate_iff.mpr (Or.inl h))
    rw [orthogonal_orthogonal hb.nondegenerate hb.isSymm.isRefl] at hc
    obtain ⟨t, ht⟩ := hb.exists_apply_self_neg
    obtain ⟨a, ha, c, hcW, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := t))
    have hca : b c a = 0 := ha c hcW
    have haa : 0 ≤ b a a := (isSpacelike_iff.mp (h a ha)).elim le_of_lt fun h0 ↦ by simp [h0]
    refine ⟨c, hcW, isTimelike_iff.mpr ?_⟩
    simp only [map_add, LinearMap.add_apply, hca, hb.isSymm.eq a c] at ht
    linarith
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact isSpacelike_zero b
    · exact isSpacelike_iff.mpr
        (Or.inl (hb.apply_self_pos_of_apply_eq_zero (isTimelike_iff.mp hv) (hw v hvW) hw0))

/-- **The orthogonal complement of a spacelike subspace is timelike.** For a Lorentzian form, `W^⊥`
contains a timelike vector exactly when all vectors of `W` are spacelike. -/
theorem exists_isTimelike_orthogonal_iff (hb : b.IsLorentzian) :
    (∃ w ∈ b.orthogonal W, b.IsTimelike w) ↔ ∀ w ∈ W, b.IsSpacelike w := by
  have := hb.finiteDimensional
  rw [← hb.forall_isSpacelike_orthogonal_iff, orthogonal_orthogonal hb.nondegenerate
    hb.isSymm.isRefl]

/-- **Spacelike hyperplanes.** For a Lorentzian form, the kernel of a covector `ξ` is spacelike
exactly when `ξ^♯ = (b.toDual _).symm ξ` is timelike. -/
theorem forall_isSpacelike_ker_iff [FiniteDimensional ℝ V] (hb : b.IsLorentzian)
    (ξ : Module.Dual ℝ V) :
    (∀ w ∈ LinearMap.ker ξ, b.IsSpacelike w) ↔
      b.IsTimelike ((b.toDual hb.nondegenerate).symm ξ) := by
  rw [ker_eq_orthogonal_span_toDual_symm hb.nondegenerate, hb.forall_isSpacelike_orthogonal_iff]
  refine ⟨fun ⟨w, hw, hwT⟩ ↦ ?_, fun h ↦ ⟨_, Submodule.mem_span_singleton_self _, h⟩⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact (isTimelike_smul_iff (left_ne_zero_of_smul hwT.ne_zero)).mp hwT

/-- **Timelike hyperplanes.** For a Lorentzian form and a nonzero covector `ξ`, the kernel of `ξ`
contains a timelike vector exactly when `ξ^♯ = (b.toDual _).symm ξ` has positive square. -/
theorem exists_isTimelike_ker_iff [FiniteDimensional ℝ V] (hb : b.IsLorentzian)
    {ξ : Module.Dual ℝ V} (hξ : ξ ≠ 0) :
    (∃ w ∈ LinearMap.ker ξ, b.IsTimelike w) ↔
      0 < b ((b.toDual hb.nondegenerate).symm ξ) ((b.toDual hb.nondegenerate).symm ξ) := by
  have hx0 : (b.toDual hb.nondegenerate).symm ξ ≠ 0 := by simpa using hξ
  rw [ker_eq_orthogonal_span_toDual_symm hb.nondegenerate, hb.exists_isTimelike_orthogonal_iff]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · exact (isSpacelike_iff.mp (h _ (Submodule.mem_span_singleton_self _))).resolve_right hx0
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (isSpacelike_smul_iff hc).mpr (isSpacelike_iff.mpr (Or.inl h))

end LinearMap.BilinForm.IsLorentzian
