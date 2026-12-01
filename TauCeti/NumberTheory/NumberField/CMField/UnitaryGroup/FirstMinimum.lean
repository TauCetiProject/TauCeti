/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.NumberField.House
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The first minimum of a framed hermitian space

The archimedean coordinates of a rational vector in a framed hermitian space give its
Euclidean length. There are finitely many lattice vectors of bounded length. Consequently
the first minimum, truncated at one, is positive and is attained whenever it is less than
one. The standard space has first minimum one; the minimum of the two first minima bounds
that of an orthogonal sum from below. The reciprocal of the first minimum on moved spaces
defines the height used to measure growth on adelic unitary groups.

For a compact set `S ⊆ G(s)` there is a constant `C` with `λ(V) ≤ C·λ(V·h)` for every `h ∈ S` and
every space `V` (`exists_firstMinimum_le_mul_firstMinimum_smul`), so `ht_V(gh) ≤ C·ht_V(g)` for
`h ∈ S` (`exists_height_mul_le`) and the height is bounded on compact sets. The height is left
invariant under the rational points `Γ_V` (`height_rationalEmbedding_mul`), since a rational point
carries the lattice of `V` isometrically onto that of the moved space.

The definitions of the first minimum and height follow `[ShortProof]`,
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` (`New.Space.firstMinimum`,
`New.Space.height`) in grh-lean, https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`. The proofs here use compactness and discreteness
of the rational points in the adeles; the comparison of first minima under translation and the
rational invariance of the height are not taken from that project.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Set
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The coordinates of an infinite adelic vector in the inverse archimedean frame, read in `ℂ`
at each infinite place, with the Euclidean norm on all coordinates together. -/
def adeleCoords (z : ι → InfiniteAdeleRing E) : EuclideanSpace ℂ (ι × InfinitePlace E) :=
  WithLp.toLp 2 fun p ↦ InfinitePlace.Completion.extensionEmbedding p.2
    (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z) p.1 p.2)

/-- A single coordinate of an infinite adelic vector in the inverse frame. -/
@[simp]
theorem adeleCoords_apply (z : ι → InfiniteAdeleRing E) (i : ι) (w : InfinitePlace E) :
    V.adeleCoords z (i, w) = InfinitePlace.Completion.extensionEmbedding w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ z) i w) :=
  (rfl)

/-- The coordinates of a rational vector in the inverse archimedean frame: the adelic
coordinates of its diagonal image. -/
def archCoords (y : ι → E) : EuclideanSpace ℂ (ι × InfinitePlace E) :=
  V.adeleCoords (algebraMap E (InfiniteAdeleRing E) ∘ y)

/-- The archimedean coordinates of a rational vector are the adelic coordinates of its image. -/
theorem archCoords_eq_adeleCoords (y : ι → E) :
    V.archCoords y = V.adeleCoords (algebraMap E (InfiniteAdeleRing E) ∘ y) :=
  (rfl)

/-- A single archimedean coordinate in the inverse frame. -/
@[simp]
theorem archCoords_apply (y : ι → E) (i : ι) (w : InfinitePlace E) :
    V.archCoords y (i, w) = InfinitePlace.Completion.extensionEmbedding w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w) :=
  (rfl)

/-- The zero vector has zero archimedean coordinates. -/
@[simp]
theorem archCoords_zero : V.archCoords 0 = 0 := by
  have h : algebraMap E (InfiniteAdeleRing E) ∘ (0 : ι → E) = 0 := by
    ext _
    exact map_zero _
  ext ⟨i, w⟩
  rw [archCoords_apply, h, mulVec_zero]
  exact map_zero _

/-- The archimedean coordinates are additive. -/
@[simp]
theorem archCoords_add (y z : ι → E) : V.archCoords (y + z) = V.archCoords y + V.archCoords z := by
  have h : algebraMap E (InfiniteAdeleRing E) ∘ (y + z) =
      algebraMap E (InfiniteAdeleRing E) ∘ y + algebraMap E (InfiniteAdeleRing E) ∘ z := by
    ext i
    exact map_add _ _ _
  ext ⟨i, w⟩
  simp only [PiLp.add_apply, archCoords_apply, h, mulVec_add, Pi.add_apply,
    InfiniteAdeleRing.add_apply, map_add]

/-- Negating a vector negates its archimedean coordinates. -/
@[simp]
theorem archCoords_neg (y : ι → E) : V.archCoords (-y) = -V.archCoords y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← archCoords_add, neg_add_cancel, archCoords_zero]

/-- Subtraction of rational vectors becomes subtraction in the inverse frame. -/
@[simp]
theorem archCoords_sub (y z : ι → E) : V.archCoords (y - z) = V.archCoords y - V.archCoords z := by
  simp only [sub_eq_add_neg, archCoords_add, archCoords_neg]

/-- Scaling a rational vector acts at each archimedean coordinate by the corresponding
complex embedding of the scalar. -/
theorem archCoords_smul_apply (a : E) (y : ι → E) (i : ι) (w : InfinitePlace E) :
    V.archCoords (a • y) (i, w) = w.embedding a * V.archCoords y (i, w) := by
  have h : algebraMap E (InfiniteAdeleRing E) ∘ (a • y) =
      algebraMap E (InfiniteAdeleRing E) a • (algebraMap E (InfiniteAdeleRing E) ∘ y) := by
    funext j
    exact map_mul _ _ _
  simp only [archCoords_apply, h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    InfiniteAdeleRing.mul_apply, map_mul, InfiniteAdeleRing.algebraMap_apply,
    InfinitePlace.Completion.extensionEmbedding_coe]
  rfl

/-- The archimedean coordinates determine the rational vector. -/
theorem archCoords_injective : Function.Injective V.archCoords := by
  intro y z h
  have hcoords :
      (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ y) =
        (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
          (algebraMap E (InfiniteAdeleRing E) ∘ z) := by
    funext i w
    apply (InfinitePlace.Completion.extensionEmbedding w).injective
    simpa only [archCoords_apply] using
      congrArg (fun a : EuclideanSpace ℂ (ι × InfinitePlace E) ↦ a (i, w)) h
  have heq := mulVec_injective_of_isUnit V.frame.1⁻¹.isUnit hcoords
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace E))
  funext i
  exact (algebraMap E w.Completion).injective (congrArg (fun a ↦ a i w) heq)

/-- The Euclidean length of a rational vector in the inverse archimedean frame. -/
def vectorLength (y : ι → E) : ℝ := ‖V.archCoords y‖

/-- The length is the norm of all archimedean coordinates together. -/
theorem vectorLength_def (y : ι → E) : V.vectorLength y = ‖V.archCoords y‖ :=
  (rfl)

/-- The zero vector has length zero. -/
@[simp]
theorem vectorLength_zero : V.vectorLength 0 = 0 := by
  rw [vectorLength_def, archCoords_zero, norm_zero]

/-- Lengths are nonnegative. -/
theorem vectorLength_nonneg (y : ι → E) : 0 ≤ V.vectorLength y := norm_nonneg _

/-- Only the zero vector has length zero. -/
@[simp]
theorem vectorLength_eq_zero_iff {y : ι → E} : V.vectorLength y = 0 ↔ y = 0 := by
  rw [vectorLength_def, norm_eq_zero, ← V.archCoords_zero, V.archCoords_injective.eq_iff]

/-- Negation preserves length. -/
@[simp]
theorem vectorLength_neg (y : ι → E) : V.vectorLength (-y) = V.vectorLength y := by
  rw [vectorLength_def, archCoords_neg, norm_neg, vectorLength_def]

/-- Every nonzero rational vector has positive length. -/
theorem vectorLength_pos {y : ι → E} (hy : y ≠ 0) : 0 < V.vectorLength y :=
  lt_of_le_of_ne (V.vectorLength_nonneg y) (Ne.symm (V.vectorLength_eq_zero_iff.not.2 hy))

/-- Length satisfies the triangle inequality. -/
theorem vectorLength_add_le (y z : ι → E) :
    V.vectorLength (y + z) ≤ V.vectorLength y + V.vectorLength z := by
  rw [vectorLength_def, archCoords_add]
  exact norm_add_le _ _

/-- Each local coordinate is bounded by the Euclidean length. -/
theorem norm_inv_frame_mulVec_apply_le_vectorLength (y : ι → E) (i : ι) (w : InfinitePlace E) :
    ‖((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w‖ ≤ V.vectorLength y := by
  have hnorm := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero _) (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i w)
  rw [← hnorm, vectorLength_def, ← archCoords_apply]
  exact PiLp.norm_apply_le (V.archCoords y) (i, w)

/-- A lower bound on the absolute values of a scalar at all infinite places gives the same
lower bound on its stretch factor in the Euclidean length. -/
theorem mul_vectorLength_le_vectorLength_smul (a : E) (y : ι → E) {R : ℝ}
    (hR : ∀ w : InfinitePlace E, R ≤ w a) :
    R * V.vectorLength y ≤ V.vectorLength (a • y) := by
  by_cases h : 0 ≤ R
  · rw [vectorLength_def, vectorLength_def, ← norm_smul_of_nonneg h]
    apply PiLp.norm_mono
    rintro ⟨i, w⟩
    rw [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg h, archCoords_smul_apply, norm_mul,
      InfinitePlace.norm_embedding_eq]
    exact mul_le_mul_of_nonneg_right (hR w) (norm_nonneg _)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (V.vectorLength_nonneg _)).trans
      (V.vectorLength_nonneg _)

/-- A rational lattice has only finitely many vectors of length at most a given bound. -/
theorem finite_setOf_mem_lattice_vectorLength_le (R : ℝ) :
    {y : ι → E | y ∈ V.lattice ∧ V.vectorLength y ≤ R}.Finite := by
  let B : Set (ι → InfiniteAdeleRing E) :=
    Set.pi univ fun _ ↦ Set.pi univ fun w : InfinitePlace E ↦
      Metric.closedBall (0 : w.Completion) R
  have hB : IsCompact B := by
    apply isCompact_univ_pi
    intro _
    apply isCompact_univ_pi
    intro w
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).preimage_closedBall
      (0 : w.Completion) R, map_zero]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).isClosedEmbedding
      |>.isCompact_preimage (isCompact_closedBall (0 : ℂ) R)
  let C : Set (ι → 𝔸ᶠ[E]) := Set.pi univ fun _ ↦ FiniteAdeleRing.integralAdeles (𝓞 E) E
  have hC : IsCompact C := isCompact_univ_pi fun _ ↦ FiniteAdeleRing.isCompact_integralAdeles
  -- AdeleRing is defined as the product of the infinite and finite adele rings, so a pair
  -- constructs the adele with the prescribed components.
  let T (p : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) : ι → 𝔸[E] := fun i ↦
    (((↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ p.1) i,
      ((↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ p.2) i)
  have hT : Continuous T := by
    fun_prop
  apply (TauCeti.GlobalNumberFields.finite_setOf_comp_mem_of_isCompact
    ((hB.prod hC).image hT)).subset
  intro y hy
  let u := (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
    (algebraMap E (InfiniteAdeleRing E) ∘ y)
  let v := (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y)
  have hu : u ∈ B := fun i _ w _ ↦
    mem_closedBall_zero_iff.2 ((V.norm_inv_frame_mulVec_apply_le_vectorLength y i w).trans hy.2)
  have hv : v ∈ C := fun i _ ↦ (V.mem_lattice_iff.1 hy.1) i
  refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
  have hu_inv : (↑V.frame.1 : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ u =
      algebraMap E (InfiniteAdeleRing E) ∘ y := by
    simp only [u, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hv_inv : (↑V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ v = algebraMap E 𝔸ᶠ[E] ∘ y := by
    simp only [v, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  funext i
  rw [Function.comp_apply, Prod.ext_iff, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def]
  exact ⟨congrFun hu_inv i, congrFun hv_inv i⟩

/-- The first minimum of the rational lattice, truncated at one. In rank zero it is one. -/
def firstMinimum : ℝ :=
  sInf (insert 1 (V.vectorLength '' {y | y ∈ V.lattice ∧ y ≠ 0}))

/-- The defining infimum includes one, so it also applies to the zero-dimensional space. -/
theorem firstMinimum_def : V.firstMinimum =
    sInf (insert 1 (V.vectorLength '' {y | y ∈ V.lattice ∧ y ≠ 0})) :=
  (rfl)

/-- The truncated first minimum is a least element, not merely an infimum. -/
theorem isLeast_firstMinimum :
    IsLeast (insert 1 (V.vectorLength '' {y | y ∈ V.lattice ∧ y ≠ 0})) V.firstMinimum := by
  let S : Set ℝ := insert 1 (V.vectorLength ''
    {y | y ∈ V.lattice ∧ y ≠ 0 ∧ V.vectorLength y ≤ 1})
  have hS : S.Finite := by
    have hfinite : {y | y ∈ V.lattice ∧ y ≠ 0 ∧ V.vectorLength y ≤ 1}.Finite :=
      (V.finite_setOf_mem_lattice_vectorLength_le 1).subset fun _ hy ↦ ⟨hy.1, hy.2.2⟩
    exact (hfinite.image V.vectorLength).insert 1
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S id hS (by exact ⟨1, mem_insert _ _⟩)
  have ha_one : a ≤ 1 := hmin 1 (mem_insert _ _)
  have hleast : IsLeast (insert 1 (V.vectorLength '' {y | y ∈ V.lattice ∧ y ≠ 0})) a := by
    constructor
    · rcases ha with rfl | ⟨y, hy, rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨y, ⟨hy.1, hy.2.1⟩, rfl⟩
    · rintro b (rfl | ⟨y, hy, rfl⟩)
      · exact ha_one
      · by_cases hy_one : V.vectorLength y ≤ 1
        · exact hmin _ (mem_insert_of_mem _ ⟨y, ⟨hy.1, hy.2, hy_one⟩, rfl⟩)
        · exact ha_one.trans (le_of_not_ge hy_one)
  rw [firstMinimum_def, hleast.csInf_eq]
  exact hleast

/-- The first minimum is strictly positive. -/
theorem firstMinimum_pos : 0 < V.firstMinimum := by
  rcases V.isLeast_firstMinimum.1 with h | ⟨y, hy, h⟩
  · rw [h]
    exact zero_lt_one
  · rw [← h]
    exact V.vectorLength_pos hy.2

/-- Truncation bounds the first minimum above by one. -/
theorem firstMinimum_le_one : V.firstMinimum ≤ 1 :=
  V.isLeast_firstMinimum.2 (mem_insert _ _)

/-- The first minimum bounds the length of every nonzero lattice vector. -/
theorem firstMinimum_le_vectorLength {y : ι → E} (hy : y ∈ V.lattice) (hy_ne : y ≠ 0) :
    V.firstMinimum ≤ V.vectorLength y :=
  V.isLeast_firstMinimum.2 (mem_insert_of_mem _ ⟨y, ⟨hy, hy_ne⟩, rfl⟩)

/-- Characterization of lower bounds for the truncated first minimum. -/
theorem le_firstMinimum_iff {r : ℝ} : r ≤ V.firstMinimum ↔
    r ≤ 1 ∧ ∀ y ∈ V.lattice, y ≠ 0 → r ≤ V.vectorLength y := by
  constructor
  · intro h
    exact ⟨h.trans V.firstMinimum_le_one,
      fun _ hy hy_ne ↦ h.trans (V.firstMinimum_le_vectorLength hy hy_ne)⟩
  · rintro ⟨h_one, h⟩
    rcases V.isLeast_firstMinimum.1 with hmin | ⟨y, hy, hmin⟩
    · rwa [hmin]
    · rw [← hmin]
      exact h y hy.1 hy.2

/-- If the truncation is inactive, a nonzero lattice vector attains the first minimum. -/
theorem exists_vectorLength_eq_firstMinimum (h : V.firstMinimum < 1) :
    ∃ y ∈ V.lattice, y ≠ 0 ∧ V.vectorLength y = V.firstMinimum := by
  rcases V.isLeast_firstMinimum.1 with hmin | ⟨y, hy, hmin⟩
  · exact False.elim (h.ne hmin)
  · exact ⟨y, hy.1, hy.2, hmin⟩

/-- The first minimum is one precisely when all nonzero lattice vectors have length at least one. -/
@[simp]
theorem firstMinimum_eq_one_iff : V.firstMinimum = 1 ↔
    ∀ y ∈ V.lattice, y ≠ 0 → 1 ≤ V.vectorLength y := by
  rw [le_antisymm_iff, and_iff_right V.firstMinimum_le_one, V.le_firstMinimum_iff,
    and_iff_right le_rfl]

/-- The standard integral lattice has truncated first minimum one: a nonzero coordinate is a
nonzero algebraic integer, hence has a conjugate of absolute value at least one. -/
@[simp]
theorem firstMinimum_standard : (standard E ι).firstMinimum = 1 := by
  apply (firstMinimum_eq_one_iff _).2
  intro y hy hy₀
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy₀ (funext h)
  obtain ⟨z, hz⟩ := (mem_lattice_standard_iff.mp hy) i
  have hz₀ : z ≠ 0 := fun h ↦ hi (by simpa [h] using hz.symm)
  obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hz₀
  let w := InfinitePlace.mk σ
  have hw : 1 ≤ w (y i) := hz ▸ hσ
  refine hw.trans ?_
  simpa only [frame_standard, Prod.fst_one, inv_one, Units.val_one, one_mulVec, Function.comp_apply,
    InfiniteAdeleRing.norm_algebraMap_apply] using
    (standard E ι).norm_inv_frame_mulVec_apply_le_vectorLength y i w

/-- Squared Euclidean lengths add under orthogonal sum of framed spaces. -/
theorem vectorLength_sum_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {t : κ → ℤˣ}
    (W : FramedHermitianSpace E t) (y : ι ⊕ κ → E) :
    (V.sum W).vectorLength y ^ 2 = V.vectorLength (y ∘ Sum.inl) ^ 2 +
      W.vectorLength (y ∘ Sum.inr) ^ 2 := by
  simp only [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_sum_type, archCoords_apply, frame_sum, ← map_inv,
    Prod.inv_mk, coe_fromBlocksGL, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
    Sum.elim_inl, Sum.elim_inr, Function.comp_assoc]

/-- The truncated first minimum of an orthogonal sum is at least the smaller of those of
its summands. -/
theorem min_firstMinimum_le_firstMinimum_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    {t : κ → ℤˣ} (W : FramedHermitianSpace E t) :
    min V.firstMinimum W.firstMinimum ≤ (V.sum W).firstMinimum := by
  refine ((V.sum W).le_firstMinimum_iff).2
    ⟨(min_le_left _ _).trans V.firstMinimum_le_one, fun y hy hy₀ ↦ ?_⟩
  obtain ⟨hl, hr⟩ := (V.mem_lattice_sum_iff W).mp hy
  have hsq := V.vectorLength_sum_sq W y
  by_cases h : y ∘ Sum.inl = 0
  · have h' : y ∘ Sum.inr ≠ 0 := by
      intro h'
      apply hy₀
      exact funext fun i ↦ Sum.casesOn i (congrFun h) (congrFun h')
    refine (min_le_right _ _).trans ((W.firstMinimum_le_vectorLength hr h').trans ?_)
    rw [← sq_le_sq₀ (W.vectorLength_nonneg _) ((V.sum W).vectorLength_nonneg _), hsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · refine (min_le_left _ _).trans ((V.firstMinimum_le_vectorLength hl h).trans ?_)
    rw [← sq_le_sq₀ (V.vectorLength_nonneg _) ((V.sum W).vectorLength_nonneg _), hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- A lattice vector shorter than the first minimum must be zero; zero is always shorter. -/
@[simp]
theorem vectorLength_lt_firstMinimum_iff {y : ι → E} (hy : y ∈ V.lattice) :
    V.vectorLength y < V.firstMinimum ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy_ne
    exact h.not_ge (V.firstMinimum_le_vectorLength hy hy_ne)
  · rintro rfl
    rw [vectorLength_zero]
    exact V.firstMinimum_pos

/-- The height of an adelic unitary point is the reciprocal first minimum of the moved space. -/
def height (g : adelicUnitaryGroup E s) : ℝ :=
  (MulOpposite.op g • V).firstMinimum⁻¹

/-- The height is the reciprocal first minimum in the frame `x g`. -/
theorem height_def (g : adelicUnitaryGroup E s) :
    V.height g = (MulOpposite.op g • V).firstMinimum⁻¹ :=
  (rfl)

/-- The height at the identity is the reciprocal first minimum of the base space. -/
@[simp]
theorem height_one : V.height 1 = V.firstMinimum⁻¹ := by
  rw [height_def, MulOpposite.op_one, one_smul]

/-- Heights are positive. -/
theorem height_pos (g : adelicUnitaryGroup E s) : 0 < V.height g := by
  rw [height_def]
  exact inv_pos.2 (firstMinimum_pos _)

/-- The truncation of the first minimum ensures that every height is at least one. -/
theorem one_le_height (g : adelicUnitaryGroup E s) : 1 ≤ V.height g := by
  rw [height_def]
  exact (one_le_inv₀ (firstMinimum_pos _)).2 (firstMinimum_le_one _)

/-- Taking the reciprocal of height recovers the moved first minimum. -/
@[simp]
theorem inv_height (g : adelicUnitaryGroup E s) :
    (V.height g)⁻¹ = (MulOpposite.op g • V).firstMinimum := by
  rw [height_def, inv_inv]

/-- An upper height bound is a lower first-minimum bound. -/
theorem height_le_iff (g : adelicUnitaryGroup E s) {R : ℝ} (hR : 0 < R) :
    V.height g ≤ R ↔ R⁻¹ ≤ (MulOpposite.op g • V).firstMinimum := by
  rw [height_def]
  exact inv_le_comm₀ (firstMinimum_pos _) hR

/-- Moving the base frame is left translation of the height function. -/
theorem height_smul (g h : adelicUnitaryGroup E s) :
    (MulOpposite.op g • V).height h = V.height (g * h) := by
  simp only [height_def, ← mul_smul, ← MulOpposite.op_mul]

/-! ### Comparison of first minima under translation -/


/-- The archimedean coordinates of `V` are those of the moved space `V·h` multiplied by the
archimedean component `h_∞`, read in `ℂ` at each infinite place. -/
theorem archCoords_apply_eq_sum_mul_archCoords_smul (h : adelicUnitaryGroup E s) (y : ι → E)
    (i : ι) (w : InfinitePlace E) :
    V.archCoords y (i, w) = ∑ j, InfinitePlace.Completion.extensionEmbedding w
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 i j w) *
        (MulOpposite.op h • V).archCoords y (j, w) := by
  -- `x_∞⁻¹ = h_∞ (x_∞ h_∞)⁻¹`, and the frame of `V·h` is `x h`.
  have hframe : (↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) =
      (↑(h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) *
        (↑(MulOpposite.op h • V).frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) := by
    rw [frame_smul, MulOpposite.unop_op, Prod.fst_mul, _root_.mul_inv_rev, ← Units.val_mul,
      mul_inv_cancel_left]
  rw [archCoords_apply, hframe, ← mulVec_mulVec, mulVec_apply_eq_sum, Finset.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.mul_apply, map_mul, archCoords_apply]

/-- The sum of the norms of the entries of the archimedean component of `h`, at all infinite
places: it bounds the operator norm of `h_∞` acting on archimedean coordinates. -/
private def entryNormSum (h : adelicUnitaryGroup E s) : ℝ :=
  ∑ i, ∑ j, ∑ w : InfinitePlace E,
    ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) i j w‖

private theorem continuous_entryNormSum :
    Continuous (entryNormSum : adelicUnitaryGroup E s → ℝ) := by
  unfold entryNormSum
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun w _ ↦ ?_
  have h₁ : Continuous fun h : adelicUnitaryGroup E s ↦
      ((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtypeVal)
  exact ((continuous_apply w).comp ((continuous_apply j).comp ((continuous_apply i).comp h₁))).norm

/-- Lengths in `V` are at most `entryNormSum h` times lengths in the moved space `V·h`. -/
private theorem vectorLength_le_entryNormSum_mul (h : adelicUnitaryGroup E s) (y : ι → E) :
    V.vectorLength y ≤ entryNormSum h * (MulOpposite.op h • V).vectorLength y := by
  set V' := MulOpposite.op h • V
  have hcoord (i : ι) (w : InfinitePlace E) : ‖V.archCoords y (i, w)‖ ≤
      (∑ j, ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
        Matrix ι ι (InfiniteAdeleRing E)) i j w‖) * V'.vectorLength y := by
    rw [V.archCoords_apply_eq_sum_mul_archCoords_smul h, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _), vectorLength_def]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _)
  calc V.vectorLength y ≤ ∑ p : ι × InfinitePlace E, ‖V.archCoords y p‖ := by
        rw [vectorLength_def]
        exact PiLp.norm_le_sum_norm _
    _ ≤ ∑ p : ι × InfinitePlace E, (∑ j, ‖((h : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 :
          Matrix ι ι (InfiniteAdeleRing E)) p.1 j p.2‖) * V'.vectorLength y :=
        Finset.sum_le_sum fun p _ ↦ hcoord p.1 p.2
    _ = entryNormSum h * V'.vectorLength y := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type, entryNormSum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm

-- Not `@[simp]`: `simp` rewrites `N • y` to `↑N * y` on `ι → E` first (`nsmul_eq_mul`).
/-- Scaling a vector by a natural number scales its archimedean coordinates. -/
theorem archCoords_nsmul (N : ℕ) (y : ι → E) : V.archCoords (N • y) = N • V.archCoords y :=
  map_nsmul (AddMonoidHom.mk' V.archCoords V.archCoords_add) N y

-- Not `@[simp]`, for the same reason as `archCoords_nsmul`.
/-- Scaling a vector by a natural number scales its length. -/
theorem vectorLength_nsmul (N : ℕ) (y : ι → E) : V.vectorLength (N • y) = N * V.vectorLength y := by
  rw [vectorLength_def, archCoords_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast,
    vectorLength_def]

/-- **Comparison of first minima under translation.** For a compact set `S` of `G(s)` there is a
constant `C > 0` with `λ(V) ≤ C·λ(V·h)` for every `h ∈ S` and every space `V`. -/
theorem exists_firstMinimum_le_mul_firstMinimum_smul {S : Set (adelicUnitaryGroup E s)}
    (hS : IsCompact S) : ∃ C : ℝ, 0 < C ∧ ∀ h ∈ S, ∀ V : FramedHermitianSpace E s,
      V.firstMinimum ≤ C * (MulOpposite.op h • V).firstMinimum := by
  obtain ⟨N, hN0, hN⟩ := exists_nsmul_mem_lattice_of_mem_lattice_smul hS
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (continuous_entryNormSum (E := E) (s := s)).continuousOn
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN0)
  set C := (N : ℝ) * max M 1
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hN1 (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le hC1, fun h hh V ↦ ?_⟩
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  rw [← div_le_iff₀' hCpos, le_firstMinimum_iff]
  refine ⟨(div_le_one hCpos).2 (V.firstMinimum_le_one.trans hC1), fun y hy hy0 ↦ ?_⟩
  rw [div_le_iff₀' hCpos]
  have hNy : N • y ≠ 0 := smul_ne_zero hN0 hy0
  calc V.firstMinimum ≤ V.vectorLength (N • y) :=
        V.firstMinimum_le_vectorLength (hN h hh V y hy) hNy
    _ = N * V.vectorLength y := V.vectorLength_nsmul N y
    _ ≤ N * (entryNormSum h * (MulOpposite.op h • V).vectorLength y) :=
        mul_le_mul_of_nonneg_left (V.vectorLength_le_entryNormSum_mul h y) (Nat.cast_nonneg N)
    _ ≤ C * (MulOpposite.op h • V).vectorLength y := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
          (vectorLength_nonneg _ _)
        exact ((Real.le_norm_self _).trans (hM h hh)).trans (le_max_left _ _)

/-- **Heights under right translation.** For a compact set `S` of `G(s)` there is a constant
`C > 0` with `ht_V(g h) ≤ C·ht_V(g)` for all `g ∈ G(s)` and `h ∈ S`. -/
theorem exists_height_mul_le {S : Set (adelicUnitaryGroup E s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ S, ∀ g, V.height (g * h) ≤ C * V.height g := by
  obtain ⟨C, hC, hle⟩ := exists_firstMinimum_le_mul_firstMinimum_smul hS
  refine ⟨C, hC, fun h hh g ↦ ?_⟩
  have hmin := hle h hh (MulOpposite.op g • V)
  rw [smul_smul, ← MulOpposite.op_mul] at hmin
  rw [height_def, height_def]
  calc (MulOpposite.op (g * h) • V).firstMinimum⁻¹
      ≤ ((MulOpposite.op g • V).firstMinimum / C)⁻¹ :=
        inv_anti₀ (div_pos (firstMinimum_pos _) hC) ((div_le_iff₀' hC).2 hmin)
    _ = C * (MulOpposite.op g • V).firstMinimum⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- The height is bounded on compact sets. -/
theorem exists_height_le_of_isCompact {S : Set (adelicUnitaryGroup E s)} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ h ∈ S, V.height h ≤ C := by
  obtain ⟨C, -, hC⟩ := V.exists_height_mul_le hS
  exact ⟨C * V.height 1, fun h hh ↦ by simpa only [one_mul] using hC h hh 1⟩


/-! ### Invariance of the height under rational points -/


/-- A rational point `γ ∈ U(J)(E⁺)` carries the archimedean coordinates of `y` in `V` to those of
`γ y` in the moved space `V·(x⁻¹ γ x)`. -/
@[simp]
theorem archCoords_smul_rationalEmbedding_mulVec (γ : unitaryGroupOf V.gram) (y : ι → E) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).archCoords (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      V.archCoords y := by
  -- `(γ x_∞)⁻¹ (γ y) = x_∞⁻¹ y`
  have hvec : algebraMap E (InfiniteAdeleRing E) ∘ (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) =
      (↑(GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (γ : GL ι E)) :
        Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (algebraMap E (InfiniteAdeleRing E) ∘ y) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  ext ⟨i, w⟩
  rw [archCoords_apply, archCoords_apply, hvec, mulVec_mulVec, ← Units.val_mul,
    frame_smul_rationalEmbedding_fst, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- A rational point `γ` preserves lengths: `‖γ y‖_{V·(x⁻¹ γ x)} = ‖y‖_V`. -/
@[simp]
theorem vectorLength_smul_rationalEmbedding_mulVec (γ : unitaryGroupOf V.gram) (y : ι → E) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).vectorLength
      (((γ : GL ι E) : Matrix ι ι E) *ᵥ y) = V.vectorLength y := by
  rw [vectorLength_def, vectorLength_def, archCoords_smul_rationalEmbedding_mulVec]

/-- **Rational points preserve the first minimum**: `λ(V·(x⁻¹ γ x)) = λ(V)`. -/
@[simp]
theorem firstMinimum_smul_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (MulOpposite.op (V.rationalEmbedding γ) • V).firstMinimum = V.firstMinimum := by
  set V' := MulOpposite.op (V.rationalEmbedding γ) • V
  set A : Matrix ι ι E := ((γ : GL ι E) : Matrix ι ι E)
  set A' : Matrix ι ι E := ((γ⁻¹ : GL ι E) : Matrix ι ι E)
  have hAA' (z : ι → E) : A *ᵥ (A' *ᵥ z) = z := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hA'A (z : ι → E) : A' *ᵥ (A *ᵥ z) = z := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  refine le_antisymm ((le_firstMinimum_iff _).2 ⟨firstMinimum_le_one _, fun y hy hy0 ↦ ?_⟩)
    ((le_firstMinimum_iff _).2 ⟨firstMinimum_le_one _, fun z hz hz0 ↦ ?_⟩)
  · -- `γ y` is a nonzero vector of the lattice of `V'` of the same length as `y`
    have hAy : A *ᵥ y ≠ 0 := fun h0 ↦ hy0 (by rw [← hA'A y, h0, mulVec_zero])
    rw [← V.vectorLength_smul_rationalEmbedding_mulVec γ y]
    exact V'.firstMinimum_le_vectorLength
      ((V.mulVec_mem_lattice_smul_rationalEmbedding_iff γ).2 hy) hAy
  · -- `z = γ (γ⁻¹ z)` with `γ⁻¹ z` a nonzero vector of the lattice of `V`
    have hz' : A' *ᵥ z ∈ V.lattice := by
      rw [← V.mulVec_mem_lattice_smul_rationalEmbedding_iff γ, hAA']
      exact hz
    have hz0' : A' *ᵥ z ≠ 0 := fun h0 ↦ hz0 (by rw [← hAA' z, h0, mulVec_zero])
    rw [← hAA' z, V.vectorLength_smul_rationalEmbedding_mulVec γ]
    exact V.firstMinimum_le_vectorLength hz' hz0'

/-- **The height is left invariant under the rational points**: `ht_V(γ g) = ht_V(g)` for
`γ ∈ Γ_V`. -/
@[simp]
theorem height_rationalEmbedding_mul (γ : unitaryGroupOf V.gram) (g : adelicUnitaryGroup E s) :
    V.height (V.rationalEmbedding γ * g) = V.height g := by
  -- in the moved space `W = V·g` the point `γ` embeds as `g⁻¹ (x⁻¹ γ x) g`
  set W := MulOpposite.op g • V
  have hW : MulOpposite.op (W.rationalEmbedding γ) • W =
      MulOpposite.op (V.rationalEmbedding γ * g) • V := by
    rw [smul_smul, ← MulOpposite.op_mul, rationalEmbedding_smul, MulOpposite.unop_op,
      MulAut.conj_apply, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [height_def, height_def, ← hW]
  exact congrArg (·⁻¹) (W.firstMinimum_smul_rationalEmbedding γ)


end TauCeti.FramedHermitianSpace
