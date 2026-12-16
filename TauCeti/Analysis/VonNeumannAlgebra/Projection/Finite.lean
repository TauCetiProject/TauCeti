/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.Infinite
public import TauCeti.Analysis.VonNeumannAlgebra.Finite
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Equivalence

/-!
# Finite projections and the finite/properly infinite decomposition

A projection `p` of a concrete von Neumann algebra `M` is **finite**
(`VonNeumannAlgebra.IsFiniteProjection`) when it is Murray–von Neumann equivalent in `M` to no
proper subprojection: every `v ∈ M` with `v⋆v = p` and `vv⋆ ≤ p` has `vv⋆ = p`. This is the
negation, inside the C⋆-algebra `M`, of Tau Ceti's `TauCeti.IsInfiniteProjection`
(`VonNeumannAlgebra.isFiniteProjection_coe_iff`), and `M` is finite in the sense of
`VonNeumannAlgebra.IsFinite` exactly when its identity is a finite projection
(`VonNeumannAlgebra.isFinite_iff_isFiniteProjection_one`).

Finiteness passes to subprojections and along Murray–von Neumann equivalence, hence along
subequivalence (`VonNeumannAlgebra.IsFiniteProjection.of_projectionSubequivalent`). The supremum
of any family of finite central projections is finite
(`VonNeumannAlgebra.isFiniteProjection_iSup`): if `z = ⨆ zᵢ` is equivalent to `f ≤ z`, cutting
the equivalence down by the central `zᵢ` gives `zᵢ ∼ zᵢ f ≤ zᵢ`, so `zᵢ ≤ f` for every `i` and
`f = z`.

Taking `z` to be the supremum of all finite central projections of `M` gives the
**finite/properly infinite decomposition**
(`VonNeumannAlgebra.existsUnique_isCentralProjection_isFiniteProjection`): there is a unique
central projection `z` such that `z` is finite, so that the summand `zM` is a finite von Neumann
algebra, and `1 - z` is properly infinite
(`VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection`), meaning that no nonzero central
cut-down `w (1 - z)` of it is finite. No countability assumption is made.

## Main declarations

* `VonNeumannAlgebra.IsFiniteProjection`: finite projections of `M`.
* `VonNeumannAlgebra.isFiniteProjection_iff_projectionEquivalent`: characterization through
  `VonNeumannAlgebra.ProjectionEquivalent`.
* `VonNeumannAlgebra.isFiniteProjection_coe_iff`: agreement with `TauCeti.IsInfiniteProjection`.
* `VonNeumannAlgebra.isFinite_iff_isFiniteProjection_one`,
  `VonNeumannAlgebra.IsFinite.isFiniteProjection`: finiteness of `M`.
* `VonNeumannAlgebra.IsFiniteProjection.of_le`,
  `VonNeumannAlgebra.IsFiniteProjection.of_projectionEquivalent`,
  `VonNeumannAlgebra.IsFiniteProjection.of_projectionSubequivalent`: permanence properties.
* `VonNeumannAlgebra.IsFiniteProjection.mul_left`, `VonNeumannAlgebra.IsFiniteProjection.mul_right`:
  central cut-downs of finite projections.
* `VonNeumannAlgebra.isFiniteProjection_iSup`: suprema of finite central projections.
* `VonNeumannAlgebra.IsCentrallyProperlyInfiniteProjection`: properly infinite projections of `M`,
  in the central sense of Kadison–Ringrose.
* `VonNeumannAlgebra.existsUnique_isCentralProjection_isFiniteProjection`: the finite/properly
  infinite decomposition.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras II*,
  Definition 6.3.1, Proposition 6.3.2 and Proposition 6.3.7.
* M. Takesaki, *Theory of Operator Algebras I*, Definition V.1.15 and Proposition V.1.19.
-/

public section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H}

/-- A projection `p` of `M` is **finite** (in the sense of Murray and von Neumann) if it is
equivalent in `M` to no proper subprojection: every `v ∈ M` with `star v * v = p` and
`v * star v ≤ p` has `v * star v = p`. -/
def IsFiniteProjection (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  IsStarProjection p ∧ p ∈ M ∧ ∀ v ∈ M, star v * v = p → v * star v ≤ p → v * star v = p

/-- Unfold the definition of a finite projection. -/
theorem isFiniteProjection_iff :
    M.IsFiniteProjection p ↔
      IsStarProjection p ∧ p ∈ M ∧ ∀ v ∈ M, star v * v = p → v * star v ≤ p → v * star v = p :=
  Iff.rfl

namespace IsFiniteProjection

/-- A finite projection is a star projection. -/
theorem isStarProjection (hp : M.IsFiniteProjection p) : IsStarProjection p :=
  hp.1

/-- A finite projection of `M` belongs to `M`. -/
theorem mem (hp : M.IsFiniteProjection p) : p ∈ M :=
  hp.2.1

/-- If `p` is a finite projection and `v ∈ M` satisfies `star v * v = p` and `v * star v ≤ p`,
then `v * star v = p`. -/
theorem mul_star_self (hp : M.IsFiniteProjection p) {v : H →L[ℂ] H} (hvM : v ∈ M)
    (hvp : star v * v = p) (hle : v * star v ≤ p) : v * star v = p :=
  hp.2.2 v hvM hvp hle

/-- A finite projection `p` is equal to every projection `q ≤ p` equivalent to it. -/
theorem eq_of_projectionEquivalent (hp : M.IsFiniteProjection p) (h : ProjectionEquivalent M p q)
    (hqp : q ≤ p) : q = p := by
  obtain ⟨v, hvM, -, hvp, rfl⟩ := projectionEquivalent_iff.1 h
  exact hp.mul_star_self hvM hvp hqp

end IsFiniteProjection

/-- A projection `p` of `M` is finite exactly when every projection `q ≤ p` equivalent to `p` in
`M` equals `p`. -/
theorem isFiniteProjection_iff_projectionEquivalent :
    M.IsFiniteProjection p ↔
      IsStarProjection p ∧ p ∈ M ∧ ∀ q, ProjectionEquivalent M p q → q ≤ p → q = p := by
  refine ⟨fun hp ↦ ⟨hp.isStarProjection, hp.mem, fun _ ↦ hp.eq_of_projectionEquivalent⟩,
    fun ⟨hp, hpM, h⟩ ↦ ⟨hp, hpM, fun v hvM hvp hle ↦ h _ ?_ hle⟩⟩
  have := ProjectionEquivalent.of_isStarProjection_star_mul_self hvM (hvp ▸ hp)
  rwa [hvp] at this

/-- A projection of `M` is finite exactly when it is not an infinite projection
(`TauCeti.IsInfiniteProjection`) of the C⋆-algebra `M`. -/
theorem isFiniteProjection_coe_iff (p : M.toStarSubalgebra) :
    M.IsFiniteProjection p ↔
      IsStarProjection (p : H →L[ℂ] H) ∧ ¬ TauCeti.IsInfiniteProjection p := by
  refine ⟨fun h ↦ ⟨h.1, fun hinf ↦ ?_⟩, fun ⟨hp, hinf⟩ ↦ ⟨hp, p.property, fun v hvM hv hle ↦ ?_⟩⟩
  · obtain ⟨_, v, hv, hle, hne⟩ := TauCeti.isInfiniteProjection_iff.1 hinf
    exact hne (Subtype.ext (h.mul_star_self v.property (congrArg Subtype.val hv)
      (Subtype.coe_le_coe.2 hle)))
  · by_contra hne
    exact hinf <| TauCeti.isInfiniteProjection_iff.2
      ⟨⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩,
        ⟨v, hvM⟩, Subtype.ext hv, Subtype.coe_le_coe.1 hle, fun h ↦ hne (congrArg Subtype.val h)⟩

/-- The zero projection is finite. -/
@[simp]
theorem isFiniteProjection_zero (M : VonNeumannAlgebra H) : M.IsFiniteProjection 0 := by
  refine ⟨.zero _, zero_mem M, fun v _ hv _ ↦ ?_⟩
  rw [star_mul_self_eq_zero] at hv
  simp [hv]

/-- A von Neumann algebra is finite exactly when its identity is a finite projection. -/
theorem isFinite_iff_isFiniteProjection_one : M.IsFinite ↔ M.IsFiniteProjection 1 :=
  ⟨fun hM ↦ ⟨.one _, one_mem M, fun _ hvM hv _ ↦ hM.mul_star_self hvM hv⟩,
    fun h ↦ (isFinite_def M).2 fun _ hvM hv ↦ h.mul_star_self hvM hv
      (TauCeti.IsPartialIsometry.of_star_mul_self_eq_one hv).isStarProjection_mul_star_self.le_one⟩

namespace IsFiniteProjection

/-- A subprojection of a finite projection is finite. -/
theorem of_le (hp : M.IsFiniteProjection p) (hq : IsStarProjection q) (hqM : q ∈ M)
    (hqp : q ≤ p) : M.IsFiniteProjection q := by
  refine isFiniteProjection_iff_projectionEquivalent.2 ⟨hq, hqM, fun e hqe hep ↦ ?_⟩
  -- Adding the complement `p - q` to both sides gives `p ∼ e + (p - q) ≤ p`.
  have hpq : IsStarProjection (p - q) := (hq.le_iff_isStarProjection_sub hp.isStarProjection).1 hqp
  have hpqM : p - q ∈ M := sub_mem hp.mem hqM
  have hqp' : q * p = q := (hq.le_iff_mul_eq_left hp.isStarProjection).1 hqp
  have he := hqe.isStarProjection_right
  have hep' : e * q = e := (he.le_iff_mul_eq_left hq).1 hep
  have heqp : e * p = e := by rw [← hep', mul_assoc, hqp']
  have hsum := hqe.add (p₂ := p - q) (q₂ := p - q)
    (by rw [mul_sub, hqp', hq.isIdempotentElem.eq, sub_self])
    (by rw [mul_sub, heqp, hep', sub_self]) (.refl hpq hpqM)
  rw [add_sub_cancel] at hsum
  have hle : e + (p - q) ≤ p := by
    calc e + (p - q) ≤ q + (p - q) := by gcongr
      _ = p := add_sub_cancel q p
  have h := hp.eq_of_projectionEquivalent hsum hle
  calc e = e + (p - q) - (p - q) := (add_sub_cancel_right e _).symm
    _ = q := by rw [h, sub_sub_cancel]

/-- A projection equivalent to a finite projection is finite. -/
theorem of_projectionEquivalent (hp : M.IsFiniteProjection p) (h : ProjectionEquivalent M p q) :
    M.IsFiniteProjection q := by
  have hq := h.isStarProjection_right
  obtain ⟨v, hvM, -, hvp, hvq⟩ := projectionEquivalent_iff.1 h
  refine (isFiniteProjection_coe_iff ⟨q, h.mem_right⟩).2
    ⟨hq, fun hinf ↦ ((isFiniteProjection_coe_iff ⟨p, hp.mem⟩).1 hp).2 ?_⟩
  -- Transport the infiniteness of `q` back to `p` along `star v`.
  refine hinf.of_star_mul_self_eq (u := star ⟨v, hvM⟩) (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [star_star]
    exact hvq
  · rw [star_star]
    exact hvp

/-- A projection subequivalent to a finite projection is finite. -/
theorem of_projectionSubequivalent (hq : M.IsFiniteProjection q)
    (h : ProjectionSubequivalent M p q) : M.IsFiniteProjection p := by
  obtain ⟨-, -, e, heq, hpe⟩ := projectionSubequivalent_iff_exists_projectionEquivalent.1 h
  exact (hq.of_le hpe.isStarProjection_right hpe.mem_right heq).of_projectionEquivalent hpe.symm

/-- Cutting a finite projection down by a central projection gives a finite projection. -/
theorem mul_left (hp : M.IsFiniteProjection p) {z : H →L[ℂ] H} (hz : M.IsCentralProjection z) :
    M.IsFiniteProjection (z * p) :=
  have hzp := hz.isStarProjection.mul hp.isStarProjection (hz.commute hp.mem)
  hp.of_le hzp (mul_mem hz.mem hp.mem) <|
    (hzp.le_iff_mul_eq_left hp.isStarProjection).2 <| by
      rw [mul_assoc, hp.isStarProjection.isIdempotentElem.eq]

/-- Cutting a finite projection down by a central projection, on the right, gives a finite
projection. -/
theorem mul_right (hp : M.IsFiniteProjection p) {z : H →L[ℂ] H} (hz : M.IsCentralProjection z) :
    M.IsFiniteProjection (p * z) := by
  rw [← (hz.commute hp.mem).eq]
  exact hp.mul_left hz

end IsFiniteProjection

/-- Every projection of a finite von Neumann algebra is finite. -/
theorem IsFinite.isFiniteProjection (hM : M.IsFinite) (hp : IsStarProjection p) (hpM : p ∈ M) :
    M.IsFiniteProjection p :=
  (isFinite_iff_isFiniteProjection_one.1 hM).of_le hp hpM hp.le_one

/-- The supremum of a family of finite central projections of `M` is finite. -/
theorem isFiniteProjection_iSup {ι : Sort*} (z : ι → M.Projection)
    (hc : ∀ i, M.IsCentralProjection (z i)) (hf : ∀ i, M.IsFiniteProjection (z i)) :
    M.IsFiniteProjection (⨆ i, z i : M.Projection) := by
  set s : M.Projection := ⨆ i, z i
  refine ⟨s.isStarProjection, s.coe_mem, fun v hvM hv hle ↦ ?_⟩
  have hequiv := ProjectionEquivalent.of_isStarProjection_star_mul_self hvM
    (hv ▸ s.isStarProjection)
  rw [hv] at hequiv
  set f : M.Projection := ⟨v * star v, hequiv.isStarProjection_right, hequiv.mem_right⟩
  -- Every `zᵢ` lies below `f`: cutting `s ∼ f` down by `zᵢ` gives `zᵢ ∼ zᵢ f ≤ zᵢ`.
  have hzf (i : ι) : z i ≤ f := by
    have hzi := (z i).isStarProjection
    have hzs : (z i : H →L[ℂ] H) * s = z i :=
      (hzi.le_iff_mul_eq_left s.isStarProjection).1 (Projection.coe_le_coe.2 (le_iSup z i))
    have hcomm := (hc i).commute f.coe_mem
    have hzf := hzi.mul f.isStarProjection hcomm
    have hle : (z i : H →L[ℂ] H) * f ≤ z i := (hzf.le_iff_mul_eq_left hzi).2 <| by
      rw [mul_assoc, ← hcomm.eq, ← mul_assoc, hzi.isIdempotentElem.eq]
    have hzequiv := hequiv.mul_left (hc i)
    rw [hzs] at hzequiv
    have heq := (hf i).eq_of_projectionEquivalent hzequiv hle
    rw [← Projection.coe_le_coe, hzi.le_iff_mul_eq_right f.isStarProjection, ← hcomm.eq]
    exact heq
  exact le_antisymm hle (Projection.coe_le_coe.2 (iSup_le hzf))

/-- A projection `p` of `M` is **properly infinite** (in the sense of Murray and von Neumann) if
none of its nonzero central cut-downs is finite: every central projection `z` of `M` with `z * p`
finite has `z * p = 0`. This is the central notion of Kadison–Ringrose, hence the name: it is
distinct as a definition from the C⋆-algebraic `TauCeti.IsProperlyInfiniteProjection`, which asks
for two orthogonal subprojections equivalent to `p`. -/
def IsCentrallyProperlyInfiniteProjection (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  IsStarProjection p ∧ p ∈ M ∧
    ∀ z, M.IsCentralProjection z → M.IsFiniteProjection (z * p) → z * p = 0

/-- Unfold the definition of a properly infinite projection. -/
theorem isCentrallyProperlyInfiniteProjection_iff :
    M.IsCentrallyProperlyInfiniteProjection p ↔ IsStarProjection p ∧ p ∈ M ∧
      ∀ z, M.IsCentralProjection z → M.IsFiniteProjection (z * p) → z * p = 0 :=
  Iff.rfl

namespace IsCentrallyProperlyInfiniteProjection

/-- A properly infinite projection is a star projection. -/
theorem isStarProjection (hp : M.IsCentrallyProperlyInfiniteProjection p) : IsStarProjection p :=
  hp.1

/-- A properly infinite projection of `M` belongs to `M`. -/
theorem mem (hp : M.IsCentrallyProperlyInfiniteProjection p) : p ∈ M :=
  hp.2.1

/-- A finite central cut-down of a properly infinite projection is zero. -/
theorem mul_left_eq_zero (hp : M.IsCentrallyProperlyInfiniteProjection p) {z : H →L[ℂ] H}
    (hz : M.IsCentralProjection z) (hzp : M.IsFiniteProjection (z * p)) : z * p = 0 :=
  hp.2.2 z hz hzp

end IsCentrallyProperlyInfiniteProjection

/-- **The finite/properly infinite decomposition.** A von Neumann algebra `M` has a unique central
projection `z` such that `z` is a finite projection and `1 - z` is properly infinite: every central
cut-down `w * (1 - z)` that is finite is zero. In other words, the central summand `zM` is finite
and `(1 - z)M` has no nonzero finite central summand. -/
theorem existsUnique_isCentralProjection_isFiniteProjection (M : VonNeumannAlgebra H) :
    ∃! z, M.IsCentralProjection z ∧ M.IsFiniteProjection z ∧
      M.IsCentrallyProperlyInfiniteProjection (1 - z) := by
  have hle : M ⊓ M.commutant ≤ M := inf_le_left
  -- `z` is the supremum, in the projection lattice of the center, of the finite central
  -- projections.
  set z := ⨆ w : {w : (M ⊓ M.commutant).Projection // M.IsFiniteProjection w}, w.val
  have hzc : M.IsCentralProjection z := z.isCentralProjection
  have hzf : M.IsFiniteProjection z := by
    have := isFiniteProjection_iSup
      (fun w : {w : (M ⊓ M.commutant).Projection // M.IsFiniteProjection w} ↦
        Projection.inclusion hle w.val)
      (fun w ↦ by simpa only [Projection.coe_inclusion] using
        w.val.isCentralProjection)
      fun w ↦ by simpa only [Projection.coe_inclusion] using w.property
    rwa [← Projection.inclusion_iSup, Projection.coe_inclusion] at this
  have hzinf : M.IsCentrallyProperlyInfiniteProjection (1 - z) := by
    refine ⟨hzc.one_sub.isStarProjection, hzc.one_sub.mem, fun w hw hwf ↦ ?_⟩
    have hwz := hw.mul hzc.one_sub
    obtain ⟨c, hc⟩ := isCentralProjection_iff_exists_projection.1 hwz
    have hcz : c ≤ z :=
      le_iSup (fun w : {w : (M ⊓ M.commutant).Projection // M.IsFiniteProjection w} ↦ w.val)
        ⟨c, hc ▸ hwf⟩
    rw [← Projection.coe_le_coe, hc,
      hwz.isStarProjection.le_iff_mul_eq_left z.isStarProjection] at hcz
    rw [← hcz, mul_assoc, hzc.isStarProjection.one_sub_mul_self, mul_zero]
  refine ⟨z, ⟨hzc, hzf, hzinf⟩, fun z' ⟨hz'c, hz'f, hz'inf⟩ ↦ ?_⟩
  -- Each of `z (1 - z')` and `z' (1 - z)` is a finite central cut-down of a properly infinite
  -- projection, hence zero.
  have h₁ : (z : H →L[ℂ] H) * (1 - z') = 0 :=
    hz'inf.mul_left_eq_zero hzc (hzf.mul_right hz'c.one_sub)
  have h₂ : z' * (1 - z) = 0 := hzinf.mul_left_eq_zero hz'c (hz'f.mul_right hzc.one_sub)
  rw [mul_sub, mul_one, sub_eq_zero] at h₁ h₂
  rw [h₂, ← (hzc.commute hz'c.mem).eq, ← h₁]

end VonNeumannAlgebra
