/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Sphere.LineQuotient
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The cylindrical end of the antipodal sphere-line quotient

The involution on the cylinder sends `(x, z)` to `(-x, -z)`. Absolute height therefore
exhausts the quotient by compact sets. Above each nonnegative cutoff the positive
representatives give smooth product coordinates, even though the level at zero is
projective. The positive levels give the cutting spheres for the projective cap.

See J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 9.42
and Definitions 9.72–9.78.
-/

public section

open Function Manifold Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.SphereLineQuotient

variable (n : ℕ)

local notation "S" => sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "Cyl" => S × ℝ
local notation "P" => ModelWithCorners.prod (𝓡 n) 𝓘(ℝ)

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- Absolute height on the quotient, measured from the central projective slice. -/
def height : C(SphereLineQuotient n, ℝ) where
  toFun := Quotient.lift (fun p : Cyl ↦ |p.2|) fun p q h ↦ by
    rcases (mk_eq_mk_iff n p q).mp (by rw [mk_def]; exact Quotient.sound h) with rfl | rfl <;> simp
  continuous_toFun := continuous_quot_lift _ continuous_snd.abs

@[simp]
theorem height_mk (p : Cyl) : height n (mk n p) = |p.2| := by
  rw [mk_def]
  rfl

/-- Every orbit has a representative whose line coordinate is its height. -/
theorem exists_mk_height (q : SphereLineQuotient n) : ∃ x : S, mk n (x, height n q) = q := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective n q
  rw [height_mk]
  rcases le_total 0 t with ht | ht
  · exact ⟨x, by rw [abs_of_nonneg ht]⟩
  · exact ⟨-x, (mk_eq_mk_iff n _ _).mpr (.inr (Prod.ext rfl (abs_of_nonpos ht)))⟩

theorem height_nonneg (q : SphereLineQuotient n) : 0 ≤ height n q := by
  obtain ⟨p, rfl⟩ := mk_surjective n q
  rw [height_mk]
  exact abs_nonneg _

/-- The truncation at height `a` is the projection of the closed half-slab from zero to `a`. -/
theorem image_mk_Icc (a : ℝ) :
    mk n '' (univ ×ˢ Icc 0 a) = {q | height n q ≤ a} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, height_mk, abs_of_nonneg hp.2.1]
    exact hp.2.2
  · intro h
    obtain ⟨x, hx⟩ := exists_mk_height n q
    exact ⟨(x, height n q), ⟨mem_univ _, height_nonneg n q, h⟩, hx⟩

/-- Every finite truncation of the sphere-line quotient is compact. -/
theorem isCompact_height_le (a : ℝ) : IsCompact {q | height n q ≤ a} := by
  rw [← image_mk_Icc]
  exact (isCompact_univ.prod isCompact_Icc).image (isQuotientCoveringMap_mk n).continuous

/-- The slice at height `a ≥ 0` is parametrized by the sphere at line coordinate `a`. -/
theorem range_mk_slice {a : ℝ} (ha : 0 ≤ a) :
    range (fun x : S ↦ mk n (x, a)) = {q | height n q = a} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact (height_mk n (x, a)).trans (abs_of_nonneg ha)
  · intro h
    obtain ⟨x, hx⟩ := exists_mk_height n q
    exact ⟨x, by rw [← (h : height n q = a)]; exact hx⟩

/-- The open end above height `a` in the quotient. -/
def cylindricalEnd (a : ℝ) : Opens (SphereLineQuotient n) :=
  ⟨{q | a < height n q}, isOpen_lt continuous_const (height n).continuous⟩

variable {a : ℝ}

@[simp]
theorem mem_cylindricalEnd (q : SphereLineQuotient n) :
    q ∈ cylindricalEnd n a ↔ a < height n q := Iff.rfl

/-- Positive representatives on a half-cylinder are unique. -/
theorem injOn_mk_prodIoiOpens (ha : 0 ≤ a) : InjOn (mk n) (prodIoiOpens S a) := by
  intro p hp q hq h
  refine ((mk_eq_mk_iff n p q).mp h).resolve_right fun he ↦ ?_
  have hp' := ha.trans_lt (mem_prodIoiOpens.mp hp)
  have hq' := ha.trans_lt (mem_prodIoiOpens.mp hq)
  rw [he] at hp'
  exact (neg_nonpos.mpr hq'.le).not_gt hp'

/-- The projected half-cylinder fills the whole end. -/
theorem image_mk_prodIoiOpens (a : ℝ) :
    mk n '' (prodIoiOpens S a : Set (Cyl)) = cylindricalEnd n a := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_cylindricalEnd, height_mk]
    exact (mem_prodIoiOpens.mp hp).trans_le (le_abs_self _)
  · intro h
    obtain ⟨x, hx⟩ := exists_mk_height n q
    exact ⟨(x, height n q), mem_prodIoiOpens.mpr ((mem_cylindricalEnd n q).mp h), hx⟩

variable (m : ℕ∞ω)

/-- The quotient projection identifies the positive half-cylinder above any nonnegative
cutoff with the corresponding end by a diffeomorphism of any regularity `m`. -/
def cylindricalEndDiffeomorph (ha : 0 ≤ a) :
    prodIoiOpens S a ≃ₘ^m⟮P, P⟯ cylindricalEnd n a :=
  let h : IsLocalDiffeomorph P P m (mk n ∘ (Subtype.val : prodIoiOpens S a → Cyl)) :=
    fun p ↦ (isLocalDiffeomorph_subtype_val p).comp (hg := isLocalDiffeomorph_mk n m _)
  h.diffeomorphOfInjectiveOfRangeEq (injOn_mk_prodIoiOpens n ha).injective
    (by rw [range_comp, Subtype.range_coe, image_mk_prodIoiOpens n a])

@[simp]
theorem coe_cylindricalEndDiffeomorph_apply (ha : 0 ≤ a) (p : prodIoiOpens S a) :
    (cylindricalEndDiffeomorph n m ha p : SphereLineQuotient n) = mk n p := by
  unfold cylindricalEndDiffeomorph
  exact IsLocalDiffeomorph.diffeomorphOfInjectiveOfRangeEq_apply_coe _ _ _ p

@[simp]
theorem mk_cylindricalEndDiffeomorph_symm (ha : 0 ≤ a) (q : cylindricalEnd n a) :
    mk n ((cylindricalEndDiffeomorph n m ha).symm q) = q := by
  rw [← coe_cylindricalEndDiffeomorph_apply n m ha, Diffeomorph.apply_symm_apply]

/-- The inverse chart recovers the positive representative, including its sphere coordinate. -/
@[simp]
theorem cylindricalEndDiffeomorph_symm_mk (ha : 0 ≤ a) {p : Cyl} (hp : p ∈ prodIoiOpens S a)
    (h : mk n p ∈ cylindricalEnd n a) :
    (cylindricalEndDiffeomorph n m ha).symm ⟨mk n p, h⟩ = ⟨p, hp⟩ := by
  have he : cylindricalEndDiffeomorph n m ha ⟨p, hp⟩ = ⟨mk n p, h⟩ :=
    Subtype.ext (coe_cylindricalEndDiffeomorph_apply n m ha _)
  rw [← he, Diffeomorph.symm_apply_apply]

/-- The axial coordinate in the end chart is precisely the quotient height. -/
@[simp]
theorem coe_cylindricalEndDiffeomorph_symm_apply_snd (ha : 0 ≤ a) (q : cylindricalEnd n a) :
    ((cylindricalEndDiffeomorph n m ha).symm q).val.2 = height n q := by
  let p := (cylindricalEndDiffeomorph n m ha).symm q
  have hp := ha.trans_lt (mem_prodIoiOpens.mp p.property)
  exact (abs_of_pos hp).symm.trans ((height_mk n p).symm.trans
    (congrArg (height n) (mk_cylindricalEndDiffeomorph_symm n m ha q)))

end TauCeti.SphereLineQuotient
