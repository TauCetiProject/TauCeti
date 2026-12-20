/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Truncation
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.RestrictScalars
public import TauCeti.Algebra.Lie.Graded.RestrictScalars

/-!
# Wall groups

Let `H` be directed wall spaces in a rational Lie algebra `L`, positively graded by `ℒ` over
positive degree data `d`, and let `G` be the completed BCH group of this grading
(`TauCeti.PositiveDegrees.completedBCHGroup`). For a supported ray `w` and an integral normal `m`,
the **wall group** `TauCeti.DirectedWallSpaces.wallGroup` is the subgroup of `G` of those `θ` whose
logarithm at each order `k` lies in the image of the supported-ray wall sum
`H.raySubmodule w m = ⨁_{a ≥ 1, a • w ∈ P} h_{a • w, m}` in the degree truncation of order `k`.
These are the groups in which the labels of walls with normal `m` and direction `w` live. For a Lie
algebra over a commutative `ℚ`-algebra, the wall groups are those of the rational wall spaces
`TauCeti.DirectedWallSpaces.restrictScalars`.

At each order the image of the ray wall sum is an abelian Lie subalgebra of the truncation, so its
exponentials commute. Consequently elements of two wall groups commute as soon as the two ray wall
sums commute in `L` (`TauCeti.DirectedWallSpaces.commute_of_mem_wallGroup`). This applies to
rationally proportional normals, even on different supported rays, and to normals each of which
annihilates the geometric direction of the other ray. In particular every wall group is abelian.

The wall group depends on `(w, m)` only through the ray wall sum: it is monotone in it, unchanged
by nonzero integral rescaling of the normal, and trivial for the zero normal and for normals not
annihilating the geometric direction of `w`. A graded Lie homomorphism carrying one ray wall sum
into another induces, through `TauCeti.GradedLieHom.completedMap`, a homomorphism between the wall
groups.

## Main definitions

* `TauCeti.DirectedWallSpaces.wallGroup`: the wall group of a supported ray and a normal.

## Main results

* `TauCeti.DirectedWallSpaces.mem_wallGroup_iff`: membership is checked order by order.
* `TauCeti.DirectedWallSpaces.commute_of_mem_wallGroup_of_proportional`: wall groups with
  rationally proportional normals commute elementwise.
* `TauCeti.DirectedWallSpaces.commute_of_mem_wallGroup_of_apply_eq_zero`: so do wall groups whose
  normals annihilate each other's geometric directions.
* `TauCeti.DirectedWallSpaces.wallGroup_isMulCommutative`: every wall group is abelian.
* `TauCeti.DirectedWallSpaces.completedMap_mem_wallGroup`: functoriality along graded Lie
  homomorphisms preserving the ray wall sums.

## References

* M. Gross, P. Hacking, S. Keel and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), §1.1, for the abelian subgroups `exp(g_{n_0}^∥)` of wall labels.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  J. London Math. Soc. 104 (2021), §2, for walls labelled in the exponentials of wall spaces.
-/

public section

namespace TauCeti.DirectedWallSpaces

variable {Γ Λ L : Type*} [AddCommGroup Γ] [DecidableEq Γ] [AddCommMonoid Λ]
  [LieRing L] [LieAlgebra ℚ L] {ρ : Γ →+ Λ} {ℒ : Γ → Submodule ℚ L} [GradedLieAlgebra ℒ]
  (H : DirectedWallSpaces ρ ℒ) (d : PositiveDegrees Γ) [IsPositiveGrading d ℒ]

/-- The **wall group** of a supported ray `w` and an integral normal `m`: the elements of the
completed BCH group whose logarithm at every order `k` lies in the order-`k` image of the
supported-ray wall sum `H.raySubmodule w m`. -/
noncomputable def wallGroup (w : SupportedRay d) (m : Λ →+ ℤ) : Subgroup (d.completedBCHGroup ℒ) :=
  ⨅ k : ℕ, ((H.truncated d k).wallRayLieSubalgebra w m).bchSubgroup.comap
    (CompletedGroup.projection k)

/-- The wall group is the intersection over all orders `k` of the preimages of the BCH subgroups
of the order-`k` ray wall Lie subalgebras. -/
theorem wallGroup_def (w : SupportedRay d) (m : Λ →+ ℤ) :
    H.wallGroup d w m = ⨅ k : ℕ, ((H.truncated d k).wallRayLieSubalgebra w m).bchSubgroup.comap
      (CompletedGroup.projection k) := (rfl)

variable {H d}

/-- An element of the completed BCH group lies in a wall group exactly when its logarithm at every
order lies in the finite-order ray wall sum. -/
@[simp]
theorem mem_wallGroup_iff {w : SupportedRay d} {m : Λ →+ ℤ} {θ : d.completedBCHGroup ℒ} :
    θ ∈ H.wallGroup d w m ↔
      ∀ k, BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k θ) ∈
        (H.truncated d k).raySubmodule w m := by
  rw [wallGroup_def, Subgroup.mem_iInf]
  exact forall_congr' fun k => Subgroup.mem_comap.trans
    (LieSubalgebra.mem_bchSubgroup.trans (mem_wallRayLieSubalgebra _ _ _ _))

/-- At every order, the logarithm of an element of a wall group is the class of an element of the
ray wall sum. -/
theorem exists_mem_raySubmodule_of_mem_wallGroup {w : SupportedRay d} {m : Λ →+ ℤ}
    {θ : d.completedBCHGroup ℒ} (hθ : θ ∈ H.wallGroup d w m) (k : ℕ) :
    ∃ x ∈ H.raySubmodule w m,
      (d.degreeIdeal ℒ k).mkQ x = BCHGroup.log (L := d.truncatedLie ℒ k)
        (CompletedGroup.projection k θ) := by
  have h := mem_wallGroup_iff.mp hθ k
  rw [truncated_raySubmodule] at h
  obtain ⟨x, hx, hxθ⟩ := Submodule.mem_map.mp h
  exact ⟨x, hx, hxθ⟩

/-- After restriction to rational scalars, the logarithm of each projection of a wall-group
element belongs to the truncated ray submodule over the original ring. -/
theorem log_mem_truncated_raySubmodule {R : Type*} [CommRing R] [LieAlgebra R L]
    {𝒢 : Γ → Submodule R L} [GradedLieAlgebra 𝒢] (H : DirectedWallSpaces ρ 𝒢)
    [IsPositiveGrading d 𝒢] [Algebra ℚ R] [IsScalarTower ℚ R L]
    {w : SupportedRay d} {m : Λ →+ ℤ}
    {g : d.completedBCHGroup (fun n => (𝒢 n).restrictScalars ℚ)}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m) (k : ℕ) :
    d.truncatedRestrictScalarsEquiv (R := ℚ) 𝒢 k
        (BCHGroup.log (L := d.truncatedLie (fun n => (𝒢 n).restrictScalars ℚ) k)
          (CompletedGroup.projection k g)) ∈ (H.truncated d k).raySubmodule w m := by
  obtain ⟨y, hy, hylog⟩ := exists_mem_raySubmodule_of_mem_wallGroup hg k
  rw [H.restrictScalars_raySubmodule, Submodule.restrictScalars_mem] at hy
  rw [← hylog, LieIdeal.mkQ_apply, PositiveDegrees.truncatedRestrictScalarsEquiv_mk]
  exact H.mkQ_mem_truncated_raySubmodule d k hy

/-- Elements of two wall groups commute when every element of the first ray wall sum commutes with
every element of the second. -/
theorem commute_of_mem_wallGroup {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    (hlie : ∀ x ∈ H.raySubmodule w m, ∀ y ∈ H.raySubmodule v m', ⁅x, y⁆ = 0)
    {θ θ' : d.completedBCHGroup ℒ} (hθ : θ ∈ H.wallGroup d w m)
    (hθ' : θ' ∈ H.wallGroup d v m') : Commute θ θ' := by
  refine CompletedGroup.ext fun k => ?_
  obtain ⟨x, hx, hxθ⟩ := exists_mem_raySubmodule_of_mem_wallGroup hθ k
  obtain ⟨y, hy, hyθ'⟩ := exists_mem_raySubmodule_of_mem_wallGroup hθ' k
  have hlog : ⁅BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k θ),
      BCHGroup.log (L := d.truncatedLie ℒ k) (CompletedGroup.projection k θ')⁆ = 0 := by
    rw [← hxθ, ← hyθ', ← LieHom.map_lie, hlie x hx y hy, map_zero]
  rw [map_mul, map_mul]
  exact (BCHGroup.commute_of_lie_log_eq_zero (L := d.truncatedLie ℒ k) hlog).eq

/-- Wall groups with rationally proportional normals commute elementwise, even when their
supported rays differ. Proportionality is a common nonzero integral rescaling. -/
theorem commute_of_mem_wallGroup_of_proportional {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    {c e : ℤ} (hc : c ≠ 0) (he : e ≠ 0) (hm : c • m = e • m')
    {θ θ' : d.completedBCHGroup ℒ} (hθ : θ ∈ H.wallGroup d w m)
    (hθ' : θ' ∈ H.wallGroup d v m') : Commute θ θ' :=
  commute_of_mem_wallGroup
    (fun _ hx _ hy => H.lie_eq_zero_of_mem_raySubmodule_of_proportional hx hy hc he hm) hθ hθ'

/-- Elements of the wall groups of `(w, m)` and `(v, m')` commute if `m` annihilates the geometric
direction of the generator of `v` and `m'` annihilates that of `w`. The normals need not be
proportional. -/
theorem commute_of_mem_wallGroup_of_apply_eq_zero {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    (hm : m (ρ v.generator) = 0) (hm' : m' (ρ w.generator) = 0)
    {θ θ' : d.completedBCHGroup ℒ} (hθ : θ ∈ H.wallGroup d w m)
    (hθ' : θ' ∈ H.wallGroup d v m') : Commute θ θ' :=
  commute_of_mem_wallGroup
    (fun _ hx _ hy => H.lie_eq_zero_of_mem_raySubmodule_of_apply_eq_zero hm hm' hx hy) hθ hθ'

/-- Every wall group is abelian. -/
instance wallGroup_isMulCommutative (w : SupportedRay d) (m : Λ →+ ℤ) :
    IsMulCommutative (H.wallGroup d w m) :=
  ⟨⟨fun a b => Subtype.ext (commute_of_mem_wallGroup_of_proportional one_ne_zero one_ne_zero rfl
    a.property b.property).eq⟩⟩

/-- The wall group is monotone in the ray wall sum. -/
theorem wallGroup_mono {w v : SupportedRay d} {m m' : Λ →+ ℤ}
    (h : H.raySubmodule w m ≤ H.raySubmodule v m') : H.wallGroup d w m ≤ H.wallGroup d v m' := by
  intro θ hθ
  refine mem_wallGroup_iff.mpr fun k => ?_
  rw [truncated_raySubmodule]
  have hk := mem_wallGroup_iff.mp hθ k
  rw [truncated_raySubmodule] at hk
  exact Submodule.map_mono h hk

/-- A trivial ray wall sum has a trivial wall group. -/
theorem wallGroup_eq_bot_of_raySubmodule_eq_bot {w : SupportedRay d} {m : Λ →+ ℤ}
    (h : H.raySubmodule w m = ⊥) : H.wallGroup d w m = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun θ hθ => CompletedGroup.ext fun k => ?_
  obtain ⟨x, hx, hxθ⟩ := exists_mem_raySubmodule_of_mem_wallGroup hθ k
  rw [h, Submodule.mem_bot] at hx
  rw [map_one]
  refine (BCHGroup.log (L := d.truncatedLie ℒ k)).injective ?_
  rw [← hxθ, hx, map_zero]
  -- As above, the unit of the order-`k` group of the tower is the unit of the BCH group.
  exact BCHGroup.log_one.symm

/-- Rescaling the normal by a nonzero integer leaves the wall group unchanged. -/
@[simp↓]
theorem wallGroup_rescale (w : SupportedRay d) (m : Λ →+ ℤ) (c : ℤ) (hc : c ≠ 0) :
    H.wallGroup d w (c • m) = H.wallGroup d w m :=
  le_antisymm (wallGroup_mono (H.raySubmodule_rescale w m c hc).le)
    (wallGroup_mono (H.raySubmodule_rescale w m c hc).ge)

/-- The zero normal has the trivial wall group. -/
@[simp]
theorem wallGroup_zero (w : SupportedRay d) : H.wallGroup d w 0 = ⊥ :=
  wallGroup_eq_bot_of_raySubmodule_eq_bot (H.raySubmodule_zero w)

/-- A normal not annihilating the geometric direction of the generator has the trivial wall
group. -/
@[simp]
theorem wallGroup_nontangent (w : SupportedRay d) (m : Λ →+ ℤ) (hm : m (ρ w.generator) ≠ 0) :
    H.wallGroup d w m = ⊥ :=
  wallGroup_eq_bot_of_raySubmodule_eq_bot (H.raySubmodule_nontangent w m hm)

/-- Normals with the same kernel have the same wall group. In particular reversing the
coorientation of a wall does not change its wall group. -/
theorem wallGroup_eq_of_ker_eq {Λ : Type*} [AddCommGroup Λ] {ρ : Γ →+ Λ}
    {H : DirectedWallSpaces ρ ℒ} (w : SupportedRay d) {m m' : Λ →+ ℤ} (hker : m.ker = m'.ker) :
    H.wallGroup d w m = H.wallGroup d w m' :=
  le_antisymm (wallGroup_mono (H.raySubmodule_eq_of_ker_eq w hker).le)
    (wallGroup_mono (H.raySubmodule_eq_of_ker_eq w hker).ge)

section Map

variable {Γ' Λ' L' : Type*} [AddCommGroup Γ'] [DecidableEq Γ']
  [AddCommMonoid Λ'] [LieRing L'] [LieAlgebra ℚ L'] {ρ' : Γ' →+ Λ'}
  {ℳ : Γ' → Submodule ℚ L'} [GradedLieAlgebra ℳ] {H' : DirectedWallSpaces ρ' ℳ}
  {e : PositiveDegrees Γ'} [IsPositiveGrading e ℳ] {T : PositiveDegreeMap d e}

/-- A graded Lie homomorphism carrying the ray wall sum of `(w, m)` into that of `(v, m')` carries
the wall group of `(w, m)` into the wall group of `(v, m')`. The hypothesis can be checked on the
homogeneous wall spaces with `TauCeti.DirectedWallSpaces.map_mem_raySubmodule`. -/
theorem completedMap_mem_wallGroup (f : GradedLieHom T ℒ ℳ) {w : SupportedRay d}
    {v : SupportedRay e} {m : Λ →+ ℤ} {m' : Λ' →+ ℤ}
    (hf : ∀ x ∈ H.raySubmodule w m, f x ∈ H'.raySubmodule v m')
    {θ : d.completedBCHGroup ℒ} (hθ : θ ∈ H.wallGroup d w m) :
    f.completedMap θ ∈ H'.wallGroup e v m' := by
  refine mem_wallGroup_iff.mpr fun k => ?_
  obtain ⟨x, hx, hxθ⟩ := exists_mem_raySubmodule_of_mem_wallGroup hθ (T.modulus k)
  have hlog := f.log_projection_completedMap k θ
  rw [← hxθ, LieIdeal.mkQ_apply, GradedLieHom.truncatedMap_mk, ← LieIdeal.mkQ_apply] at hlog
  exact Eq.mpr (congrArg (· ∈ (H'.truncated e k).raySubmodule v m') hlog)
    (H'.mkQ_mem_truncated_raySubmodule e k (hf x hx))

/-- The image of a wall group under the map induced by a graded Lie homomorphism carrying one ray
wall sum into another lies in the target wall group. -/
theorem map_completedMap_wallGroup_le (f : GradedLieHom T ℒ ℳ) {w : SupportedRay d}
    {v : SupportedRay e} {m : Λ →+ ℤ} {m' : Λ' →+ ℤ}
    (hf : ∀ x ∈ H.raySubmodule w m, f x ∈ H'.raySubmodule v m') :
    (H.wallGroup d w m).map f.completedMap ≤ H'.wallGroup e v m' :=
  Subgroup.map_le_iff_le_comap.mpr fun _ hθ => completedMap_mem_wallGroup f hf hθ

end Map

end TauCeti.DirectedWallSpaces
