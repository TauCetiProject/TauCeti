/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Analysis.InnerProductSpace.Projection.Face
public import TauCeti.RepresentationTheory.Automorphic.ArthurFamily
public import TauCeti.RepresentationTheory.Automorphic.CorootDenominator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finset.Preimage
import TauCeti.Analysis.Calculus.Hadamard.Faces
import TauCeti.Topology.Algebra.Module.Baire

/-!
# The chamber expansion in Arthur's splitting formula

Fix one chamber `P` and index its simple coroots by `ι`. A parabolic `Q` containing `P`
corresponds to a face with free coordinates `t`. Its Levi has simple coroots indexed by
`tᶜ`. Write `π t` for projection of the spectral parameter to the face. With the conventions
of `ArthurFamily.theta`, the partial denominator `θ_P^Q` is `theta ℓ tᶜ (a t)`. In particular,
`a ∅` normalizes the full denominator. For imaginary parameters evaluated as `I * ℓ i x`,
take `a t` equal to `I ^ #(tᶜ)` divided by the corresponding coroot lattice covolume.

We solve Arthur's (17.9) for the smooth functions `q t x = d'_Q(π t x)` directly by
division on successive faces. After clearing the full denominator, the multiplier of
`q t` is the product over *free* coordinates times the ratio of the two normalizations.
This construction also gives uniqueness among continuous coefficients. Agreement of the
members and these multipliers on a common face suffices to match its coefficients across
chambers, after identifying the indices and projections of their common subfaces.

`LinearIndependent.existsUnique_arthurTheta_expansion` gives the formula for a family of
independent coroots with fixed Haar measures on their spans. It uses
`Module.Basis.arthurTheta` and orthogonal projection in the given inner product.
`LinearIndependent.IsCorootExpansion` records the corresponding cleared identity, so
coefficients from different chambers can be compared using `IsChamberExpansion.eq_of_eqOn`.

For several chambers, `IsChamberExpansion.sum_inv_theta_smul_eq_sum_fiberwise`
groups the weighted sum by any labels sharing coefficients. With nonzero wall forms
and continuous regularizations of the partial sums,
`IsChamberExpansion.eq_sum_iff_of_continuous` extends the identity across the walls.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.4, (17.8)–(17.9), pp. 97–98.
-/

public section

open Finset
open scoped ContDiff

attribute [local instance] Module.Finite.span_range

namespace TauCeti.ArthurFamily

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι]

/-- Continuous face coefficients for one chamber member, specified by the identity
obtained by clearing denominators in Arthur's (17.9). -/
structure IsChamberExpansion (ℓ : ι → E →L[ℝ] ℝ) (a : Finset ι → ℂˣ)
    (π : Finset ι → E →L[ℝ] E) (d : E → F) (q : Finset ι → E → F) : Prop where
  /-- Each coefficient is continuous even at wall intersections. -/
  continuous : ∀ t, Continuous (q t)
  /-- Each coefficient factors through projection to its own face. -/
  proj : ∀ t x, q t (π t x) = q t x
  /-- The member is recovered everywhere by the cleared identity. -/
  eq_sum : ∀ x, d x = ∑ t, theta ℓ t ((a ∅ : ℂ) / a t) x • q t x

variable {ℓ ℓ' : ι → E →L[ℝ] ℝ} {a b : Finset ι → ℂˣ} {π π' : Finset ι → E →L[ℝ] E}
  {d d' : E → F} {q r : Finset ι → E → F}

namespace IsChamberExpansion

/-- Relabel the simple walls and the free coordinates of each face together. -/
theorem reindex {κ : Type*} [Fintype κ] (h : IsChamberExpansion ℓ a π d q) (e : κ ≃ ι) :
    IsChamberExpansion (ℓ ∘ e) (a ∘ e.finsetCongr) (π ∘ e.finsetCongr) d (q ∘ e.finsetCongr) := by
  refine ⟨fun t ↦ h.continuous _, fun t ↦ h.proj _, fun x ↦ ?_⟩
  rw [h.eq_sum, ← e.finsetCongr.sum_comp]
  simp [theta_def, prod_map]

/-- Restricting the cleared identity to a face drops every term except its subfaces. -/
theorem eq_sum_powerset (h : IsChamberExpansion ℓ a π d q) {t : Finset ι} {x : E}
    (hx : ∀ i ∉ t, ℓ i x = 0) :
    d x = ∑ u ∈ t.powerset, theta ℓ u ((a ∅ : ℂ) / a u) x • q u x := by
  rw [h.eq_sum]
  refine (sum_subset (subset_univ _) fun u _ hu ↦ ?_).symm
  obtain ⟨i, hi, hit⟩ := not_subset.mp (mt mem_powerset.mpr hu)
  rw [theta_def, prod_eq_zero hi (by simp [hx i hit]), mul_zero, zero_smul]

section Projection

open Submodule
open scoped RealInnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {v : J → G} {w : I → G} {d : G → F}
  {a : Finset J → ℂˣ} {q : Finset J → G → F}

/-- Restrict a chamber expansion to the face with free coordinates indexed by
`e`. The new coroots are the orthogonal projections of those free coroots.
Changing the normalizations to `a'` rescales each surviving coefficient by the
ratio of its old and new multipliers in the cleared expansion. -/
theorem comp_faceProjection
    (h : IsChamberExpansion (fun j ↦ innerSL ℝ (v j)) a (faceProjection ℝ v) d q)
    (e : I ↪ J) (hw : ∀ i, w i = faceProjection ℝ v (univ.map e) (v (e i)))
    (a' : Finset I → ℂˣ) :
    IsChamberExpansion (fun i ↦ innerSL ℝ (w i)) a' (faceProjection ℝ w)
      (d ∘ faceProjection ℝ v (univ.map e))
      (fun s x ↦ (((a ∅ : ℂ) / a (s.map e)) / ((a' ∅ : ℂ) / a' s)) • q (s.map e) x) := by
  let t := univ.map e
  have hi (i : I) (x : G) : ⟪w i, x⟫ = ⟪v (e i), faceProjection ℝ v t x⟫ := by
    rw [hw, faceProjection_def, inner_starProjection_left_eq_right]
  have hfix (s : Finset I) (x : G) (hx : faceProjection ℝ v (s.map e) x = x) :
      faceProjection ℝ v t x = x ∧ faceProjection ℝ w s x = x := by
    rw [faceProjection_eq_self_iff] at hx
    have ht : faceProjection ℝ v t x = x := (faceProjection_eq_self_iff _ _ _).mpr
      (fun j hj ↦ hx j (fun hj' ↦ hj ((map_subset_map (f := e)).mpr (subset_univ s) hj')))
    refine ⟨ht, (faceProjection_eq_self_iff _ _ _).mpr fun i his ↦ ?_⟩
    rw [hi, ht]
    exact hx _ (by simpa using his)
  have hp (s : Finset I) :
      faceProjection ℝ v (s.map e) ∘L faceProjection ℝ v t = faceProjection ℝ v (s.map e) ∧
      faceProjection ℝ v (s.map e) ∘L faceProjection ℝ w s = faceProjection ℝ v (s.map e) := by
    simp only [faceProjection_def]
    simp only [faceProjection_def, starProjection_eq_self_iff] at hfix
    constructor <;> apply starProjection_comp_starProjection_of_le <;> intro x hx
    · exact (hfix s x hx).1
    · exact (hfix s x hx).2
  refine ⟨fun s ↦ (h.continuous _).const_smul _, fun s x ↦ ?_, fun x ↦ ?_⟩
  · rw [← h.proj (s.map e) (faceProjection ℝ w s x), ← ContinuousLinearMap.comp_apply,
      (hp s).2, h.proj]
  · have hz : ∀ j ∉ t, ⟪v j, faceProjection ℝ v t x⟫ = 0 := by
      rw [← faceProjection_eq_self_iff, faceProjection_def, starProjection_eq_self_iff]
      simp
    have hs : t.powerset = univ.map (mapEmbedding e).toEmbedding := by
      ext s
      simp [t, subset_map_iff, eq_comm]
    rw [Function.comp_apply, h.eq_sum_powerset hz, hs, sum_map]
    refine sum_congr rfl fun s _ ↦ ?_
    have hq : q (s.map e) (faceProjection ℝ v t x) = q (s.map e) x := by
      rw [← h.proj, ← ContinuousLinearMap.comp_apply, (hp s).1, h.proj]
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, theta_def,
      innerSL_apply_apply, prod_map, hi, hq, smul_smul]
    congr 1
    field_simp

end Projection

/-- The coefficient at the common kernel is the original member restricted there. -/
theorem empty_apply (h : IsChamberExpansion ℓ a π d q) (x : E)
    (hx : ∀ i, ℓ i (π ∅ x) = 0) : q ∅ x = d (π ∅ x) := by
  simpa [h.proj] using (h.eq_sum_powerset (t := ∅) (x := π ∅ x) fun i _ ↦ hx i).symm

section Regular

variable [DecidableEq ι]

private theorem inv_theta_smul_eq_sum_iff {x : E} (hx : ∀ i, ℓ i x ≠ 0) :
    (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x ↔
      d x = ∑ t, theta ℓ t ((a ∅ : ℂ) / a t) x • q t x := by
  have hn (t : Finset ι) : (∏ i ∈ t, (ℓ i x : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i)
  rw [inv_smul_eq_iff₀ (by rw [theta_def]; exact mul_ne_zero (a ∅).ne_zero (hn _)), smul_sum]
  refine iff_of_eq (congrArg (d x = ·) (sum_congr rfl fun t _ ↦ ?_))
  rw [smul_smul, theta_def, theta_def, theta_def, ← prod_mul_prod_compl t]
  congr 1
  field_simp [hn tᶜ]

/-- Arthur's (17.9) on the complement of the coroot walls. -/
theorem inv_theta_smul_eq_sum (h : IsChamberExpansion ℓ a π d q) {x : E}
    (hx : ∀ i, ℓ i x ≠ 0) :
    (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x :=
  (inv_theta_smul_eq_sum_iff hx).mpr (h.eq_sum x)

/-- A continuous solution of (17.9) off the walls satisfies the cleared formula everywhere.
In particular the uniqueness theorem applies to coefficients obtained by other methods. -/
theorem of_inv_theta_smul_eq_sum (hℓ : ∀ i, ℓ i ≠ 0) (hd : Continuous d)
    (hq : ∀ t, Continuous (q t)) (hp : ∀ t x, q t (π t x) = q t x)
    (he : ∀ x, (∀ i, ℓ i x ≠ 0) →
      (theta ℓ univ (a ∅) x)⁻¹ • d x = ∑ t, (theta ℓ tᶜ (a t) x)⁻¹ • q t x) :
    IsChamberExpansion ℓ a π d q := by
  refine ⟨hq, hp, congrFun (Continuous.ext_on
    (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero hℓ) hd ?_ ?_)⟩
  · simp only [theta_def]
    exact continuous_finsetSum _ fun t _ ↦ (continuous_const.mul (continuous_finsetProd t
      fun i _ ↦ Complex.continuous_ofReal.comp (ℓ i).continuous)).smul (hq t)
  · exact fun x hx ↦ (inv_theta_smul_eq_sum_iff hx).mp (he x hx)

end Regular

/-- Compare two chambers along a face after labelling their common subfaces alike.
Only the cleared multipliers on this face need to match. In particular the individual
coroot equations and covolumes may differ. -/
theorem eq_of_eqOn (h : IsChamberExpansion ℓ a π d q) (h' : IsChamberExpansion ℓ' b π' d' r)
    {t : Finset ι} (hπ : ∀ u ⊆ t, ∀ i, (ℓ i).comp (π u) = 0 ↔ i ∉ u)
    (hp : ∀ u ⊆ t, π u = π' u)
    (hface : ∀ x, (∀ i ∉ t, ℓ i x = 0) → ∀ i ∉ t, ℓ' i x = 0)
    (hθ : ∀ x, (∀ i ∉ t, ℓ i x = 0) → ∀ u ⊆ t,
      theta ℓ u ((a ∅ : ℂ) / a u) x = theta ℓ' u ((b ∅ : ℂ) / b u) x)
    (hd : Set.EqOn d d' {x | ∀ i ∉ t, ℓ i x = 0}) :
    ∀ u ⊆ t, q u = r u := by
  let scale := fun (f : Finset ι → E → F) u x ↦ ((a ∅ : ℂ) / a u) • f u x
  have hs (f : Finset ι → E → F) (u : Finset ι) (x : E) :
      (∏ i ∈ u, ℓ i x) • scale f u x = theta ℓ u ((a ∅ : ℂ) / a u) x • f u x := by
    rw [← Complex.coe_smul, Complex.ofReal_prod, theta_def, mul_comm, mul_smul]
  have he (x : E) (hx : ∀ i ∉ t, ℓ i x = 0) :
      ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • scale q u x =
        ∑ u ∈ t.powerset, (∏ i ∈ u, ℓ i x) • scale r u x := by
    simp_rw [hs]
    rw [← h.eq_sum_powerset hx, hd hx, h'.eq_sum_powerset (hface x hx)]
    exact sum_congr rfl fun u hu ↦ by rw [hθ x hx u (mem_powerset.mp hu)]
  have hqr := eq_of_sum_prod_smul_eq_on_face hπ
    (q := scale q) (r := scale r)
    (fun u _ ↦ ⟨(h.continuous u).const_smul _, fun x ↦ by simp only [scale, h.proj]⟩)
    (fun u hu ↦ ⟨(h'.continuous u).const_smul _, fun x ↦ by simp only [scale, hp u hu, h'.proj]⟩)
    he
  intro u hu
  funext x
  exact MulAction.injective₀ (div_ne_zero (a ∅).ne_zero (a u).ne_zero) (congrFun (hqr u hu) x)

/-- The continuous coefficients for fixed projections and denominators are unique. -/
theorem unique (h : IsChamberExpansion ℓ a π d q) (h' : IsChamberExpansion ℓ a π d r)
    (hπ : ∀ t i, (ℓ i).comp (π t) = 0 ↔ i ∉ t) : q = r := by
  funext t
  exact h.eq_of_eqOn h' (fun u _ ↦ hπ u) (fun _ _ ↦ rfl) (fun _ hx ↦ hx)
    (fun _ _ _ _ ↦ rfl) (Set.eqOn_refl _ _) t (subset_univ t)

section Splitting

variable {P Q : Type*} {ι : P → Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
  [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
  {ℓ : ∀ p, ι p → E →L[ℝ] ℝ} {a : ∀ p, Finset (ι p) → ℂˣ}
  {π : ∀ p, Finset (ι p) → E →L[ℝ] E} {d : P → E → F} {q : Q → E → F}
  {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  (face : (Σ p, Finset (ι p)) → Q)
  (h : ∀ p, IsChamberExpansion (ℓ p) (a p) (π p) (d p) (fun t ↦ q (face ⟨p, t⟩)))
  (B : A →L[ℂ] F →L[ℂ] G)

include h

/-- **Splitting off the walls.** At a parameter where all wall forms are nonzero,
group a weighted sum of chamber expansions by the supplied labels `face ⟨p, t⟩`.
Terms with the same label share a coefficient. The inner sum uses the complementary
coordinates and their own normalizations. A bilinear pairing allows
both scalar weights and ordered operator products. -/
theorem sum_inv_theta_smul_eq_sum_fiberwise (c : P → A) {x : E}
    (hx : ∀ p i, ℓ p i x ≠ 0) :
    ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • B (c p) (d p x) =
      ∑ y, B (∑ u : {u // face u = y},
        (theta (ℓ u.val.1) u.val.2ᶜ (a u.val.1 u.val.2) x)⁻¹ • c u.val.1) (q y x) := by
  let w := fun u : Σ p, Finset (ι p) ↦ (theta (ℓ u.1) u.2ᶜ (a u.1 u.2) x)⁻¹ • c u.1
  calc
    _ = ∑ u, B (w u) (q (face u) x) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [← map_smul, (h p).inv_theta_smul_eq_sum (hx p), map_sum]
      simp only [w, map_smul, _root_.smul_apply]
    _ = _ := by
      rw [← Fintype.sum_fiberwise face]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [map_sum, _root_.sum_apply]
      exact sum_congr rfl fun u _ ↦ by rw [u.property]

/-- **Continuous splitting.** Suppose the wall forms are nonzero and `C y`
continuously regularizes the partial sum for each label `y`. A continuous function
agrees with the weighted chamber sum off the walls exactly when it equals the sum
of these regularizations acting on the shared coefficients everywhere, including
at zero. This is the regrouping step in Arthur's (17.8). -/
theorem eq_sum_iff_of_continuous (hℓ : ∀ p i, ℓ p i ≠ 0) (c : P → E → A)
    {C : Q → E → A} (hC : ∀ y, Continuous (C y))
    (hreg : ∀ y x, (∀ p i, ℓ p i x ≠ 0) →
      C y x = ∑ u : {u // face u = y},
        (theta (ℓ u.val.1) u.val.2ᶜ (a u.val.1 u.val.2) x)⁻¹ • c u.val.1 x)
    {g : E → G} (hg : Continuous g) :
    g = (fun x ↦ ∑ y, B (C y x) (q y x)) ↔
      ∀ x, (∀ p i, ℓ p i x ≠ 0) →
        g x = ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • B (c p x) (d p x) := by
  have hd := ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
    (f := fun u : Σ p, ι p ↦ ℓ u.1 u.2) (fun u ↦ hℓ u.1 u.2)
  simp only [Sigma.forall] at hd
  have he (x) (hx : ∀ p i, ℓ p i x ≠ 0) :
      ∑ p, (theta (ℓ p) univ (a p ∅) x)⁻¹ • B (c p x) (d p x) = ∑ y, B (C y x) (q y x) := by
    rw [sum_inv_theta_smul_eq_sum_fiberwise face h B (fun p ↦ c p x) hx]
    exact sum_congr rfl fun y _ ↦ by rw [hreg y x hx]
  refine ⟨fun h' x hx ↦ by rw [h']; exact (he x hx).symm, fun h' ↦ ?_⟩
  refine Continuous.ext_on hd hg (continuous_finsetSum _ fun y _ ↦ ?_)
    (fun x hx ↦ (h' x hx).trans (he x hx))
  by_cases hy : ∃ u, face u = y
  · obtain ⟨⟨p, t⟩, rfl⟩ := hy
    exact (B.continuous.comp (hC _)).clm_apply ((h p).continuous t)
  -- Unused labels have zero partial sum, so no regularity of their q is required.
  have hzero : C y = 0 := by
    have : IsEmpty {u // face u = y} := ⟨fun u ↦ hy ⟨_, u.property⟩⟩
    exact Continuous.ext_on hd (hC y) continuous_zero fun x hx ↦ by simp [hreg y x hx]
  simp only [hzero, Pi.zero_apply, map_zero, _root_.zero_apply]
  exact continuous_const

end Splitting

end IsChamberExpansion

/-- Every smooth chamber member has smooth coefficients in (17.9), unique even among
continuous coefficients. The projection hypotheses hold for orthogonal projections
to the common kernels of the omitted coordinates. -/
theorem _root_.ContDiff.exists_contDiff_isChamberExpansion (hd : ContDiff ℝ ∞ d)
    (a : Finset ι → ℂˣ) (hπ : ∀ t i, (ℓ i).comp (π t) = 0 ↔ i ∉ t)
    (hfix : ∀ t x, (∀ i ∉ t, ℓ i x = 0) → π t x = x) :
    ∃ q, (∀ t, ContDiff ℝ ∞ (q t)) ∧ IsChamberExpansion ℓ a π d q ∧
      ∀ r, IsChamberExpansion ℓ a π d r → r = q := by
  obtain ⟨f, ⟨hf, hp, he⟩, _⟩ := hd.existsUnique_sum_prod_smul_of_projection hπ hfix
  let q := fun t x ↦ ((a t : ℂ) / a ∅) • f t x
  have hq (t) : ContDiff ℝ ∞ (q t) := (hf t).const_smul _
  have h : IsChamberExpansion ℓ a π d q := by
    refine ⟨fun t ↦ (hq t).continuous, fun t x ↦ by simp only [q, hp], fun x ↦ ?_⟩
    rw [he]
    refine sum_congr rfl fun t _ ↦ ?_
    dsimp only [q]
    rw [← Complex.coe_smul, Complex.ofReal_prod, theta_def, smul_smul]
    congr 1
    field_simp
  exact ⟨q, hq, h, fun r hr ↦ hr.unique h hπ⟩

end TauCeti.ArthurFamily

namespace LinearIndependent

open MeasureTheory Module Submodule ZLattice TauCeti TauCeti.ArthurFamily
open scoped RealInnerProductSpace

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {v : ι → E}

/-- On the span of a subset of the coroots, evaluation of the imaginary parameter
`I * ⟪x, ·⟫` gives the chamber denominator with one factor of `I` per coroot and
the covolume computed inside that span. -/
theorem arthurTheta_span_eq_theta {s : Finset ι}
    (hs : LinearIndependent ℝ (v ∘ (Subtype.val : ↥s → ι)))
    (μ : Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (x : E) :
    let V := span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))
    let ξ := Complex.I • Complex.ofRealCLM.toLinearMap.comp (innerₗ E x)
    (Basis.span hs).arthurTheta μ (ξ.comp V.subtype) =
      theta (fun i ↦ _root_.innerSL ℝ (v i)) s
        (Complex.I ^ #s / (covolume (span ℤ (Set.range (Basis.span hs))) μ : ℂ)) x := by
  dsimp only
  rw [theta_def, (Basis.span hs).arthurTheta_eq_mul_prod_of_apply_eq_mul μ
    (a := fun _ ↦ Complex.I) (x := fun i ↦ (⟪v i, x⟫ : ℂ))]
  · simp
  · intro i
    simp [real_inner_comm x]

variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The cleared chamber expansion for independent simple coroots with their own span
measures. Its coefficients are functions on the full parameter space pulled back from
the corresponding faces. -/
abbrev IsCorootExpansion (hv : LinearIndependent ℝ v)
    (μ : ∀ s : Finset ι, Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [∀ s, (μ s).IsAddHaarMeasure] (d : E → F) (q : Finset ι → E → F) : Prop :=
  IsChamberExpansion (fun i ↦ _root_.innerSL ℝ (v i))
    (fun t ↦ (hv.comp (Subtype.val : ↥(tᶜ) → ι) Subtype.val_injective).arthurNormalization (μ tᶜ))
    (faceProjection ℝ v) d q

/-- With orthogonal projections and coroot covolumes the smooth coefficients exist
and are unique among continuous solutions of the cleared formula. -/
theorem exists_contDiff_isCorootExpansion (hv : LinearIndependent ℝ v)
    (μ : ∀ s : Finset ι, Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [∀ s, (μ s).IsAddHaarMeasure] {d : E → F} (hd : ContDiff ℝ ∞ d) :
    ∃ q, (∀ t, ContDiff ℝ ∞ (q t)) ∧ hv.IsCorootExpansion μ d q ∧
      ∀ r, hv.IsCorootExpansion μ d r → r = q := by
  apply hd.exists_contDiff_isChamberExpansion _ hv.innerSL_comp_faceProjection_eq_zero_iff
  intro t x hx
  rw [faceProjection_eq_self_iff]
  simpa only [innerSL_apply_apply] using hx

/-- The chamber expansion with the actual coroot denominators. For each subset `s` of
simple coroots, `μ s` is a fixed Haar measure on their real span. The term with free
coordinates `t` uses the complementary coroots and the orthogonal projection away from
their span. Independent coroots need not span the entire parameter space. -/
theorem existsUnique_arthurTheta_expansion (hv : LinearIndependent ℝ v)
    (μ : ∀ s : Finset ι, Measure (span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))))
    [∀ s, (μ s).IsAddHaarMeasure] {d : E → F} (hd : ContDiff ℝ ∞ d) :
    let V := fun s : Finset ι ↦ span ℝ (Set.range (v ∘ (Subtype.val : ↥s → ι)))
    let b := fun s : Finset ι ↦ Basis.span (hv.comp (Subtype.val : ↥s → ι) Subtype.val_injective)
    haveI : ∀ s, FiniteDimensional ℝ (V s) := fun s ↦ (b s).finiteDimensional_of_finite
    let ξ := fun x ↦ Complex.I • Complex.ofRealCLM.toLinearMap.comp (innerₗ E x)
    ∃! q : Finset ι → E → F, (∀ t, ContDiff ℝ ∞ (q t)) ∧
      (∀ t x, q t ((V tᶜ)ᗮ.starProjection x) = q t x) ∧
      ∀ x, (∀ i, ⟪v i, x⟫ ≠ 0) →
        ((b univ).arthurTheta (μ univ) ((ξ x).comp (V univ).subtype))⁻¹ • d x =
          ∑ t, ((b tᶜ).arthurTheta (μ tᶜ) ((ξ x).comp (V tᶜ).subtype))⁻¹ • q t x := by
  intro V b ξ
  have : ∀ s, FiniteDimensional ℝ (V s) := fun s ↦ (b s).finiteDimensional_of_finite
  let ℓ := fun i ↦ _root_.innerSL ℝ (v i)
  let a := fun t : Finset ι ↦
    (hv.comp (Subtype.val : ↥(tᶜ) → ι) Subtype.val_injective).arthurNormalization (μ tᶜ)
  obtain ⟨q, hq, h, hu⟩ := hv.exists_contDiff_isCorootExpansion μ hd
  have hθ (t : Finset ι) (x : E) :
      (b tᶜ).arthurTheta (μ tᶜ) ((ξ x).comp (V tᶜ).subtype) = theta ℓ tᶜ (a t) x := by
    dsimp only [a]
    rw [coe_arthurNormalization]
    exact arthurTheta_span_eq_theta _ _ _
  have hfull (x : E) :
      (b univ).arthurTheta (μ univ) ((ξ x).comp (V univ).subtype) = theta ℓ univ (a ∅) x := by
    rw [← compl_empty]
    exact hθ ∅ x
  refine ⟨q, ⟨hq, ?_, fun x hx ↦ ?_⟩, fun r hr ↦ hu r ?_⟩
  · simpa only [faceProjection_def] using h.proj
  · simp_rw [hfull, hθ]
    apply h.inv_theta_smul_eq_sum
    simpa only [innerSL_apply_apply] using hx
  · refine IsChamberExpansion.of_inv_theta_smul_eq_sum
      (fun i hi ↦ (hv.innerSL_comp_faceProjection_eq_zero_iff univ i).mp (by simp [hi])
        (mem_univ _))
      hd.continuous (fun t ↦ (hr.1 t).continuous)
      (by simpa only [faceProjection_def] using hr.2.1) fun x hx ↦ ?_
    simp only [innerSL_apply_apply] at hx
    simpa only [hfull, hθ] using hr.2.2 x hx

end LinearIndependent
