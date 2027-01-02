/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Burnside
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.QuotientGroup.Basic

/-!
# Double cosets as orbits

For subgroups `H` and `K` of a group `G`, a double coset is an orbit in two ways.

The double coset `KsH` is the preimage in `G` of the `K`-orbit of the coset `sH`
(`TauCeti.preimage_orbit_eq_doubleCoset`), so the partition of `G ⧸ H` into `K`-orbits is the
partition of `G` into `K`-`H` double cosets.

Globally, the diagonal action of `G` on `(G ⧸ H) × (G ⧸ K)` has
orbits in bijection with the double cosets `H \ G / K`: the orbit of `(aH, bK)` is recorded by the
double coset `H a⁻¹ b K`, and every orbit meets the slice `{(H, gK) | g : G}`.

Combining that bijection with Burnside's lemma counts double cosets by a sum of fixed-point
numbers, which is the group-theoretic half of the statement that the permutation character of
`G` on `G ⧸ H` pairs with the permutation character on `G ⧸ K` to `#(H \ G / K)`.

## Main definitions

* `TauCeti.doubleCosetEquivOrbitQuotient`: the bijection
  `H \ G / K ≃ ((G ⧸ H) × (G ⧸ K)) / G`.
* `TauCeti.doubleCosetQuotientEquivOrbitRelQuotient`: the class set `Γ \ G / J` as the orbit
  space of `J` acting on `G ⧸ Γ`, by `Γ g J ↦ J • g⁻¹ Γ`.
* `TauCeti.doubleCosetRangeEquivOrbitRelQuotient`: for a group `Γ` acting on `G ⧸ U` through a
  homomorphism `φ : Γ →* G`, the bijection `φ(Γ) \ G / U ≃ Γ \ (G ⧸ U)`, by `φ(Γ) g U ↦ Γ • gU`.
* `TauCeti.orbitRelQuotientEquivOrbitRelQuotient`: the orbits of `J` on `G ⧸ Γ` correspond to
  the orbits of `Γ` on `G ⧸ J`, by `J • gΓ ↦ Γ • g⁻¹J`.
* `Subgroup.doubleCosetStabilizerEquivOrbitRelQuotient`: the double cosets
  `Γ \ G / stabilizer G p` are the `Γ`-orbits on the `G`-orbit of `p`, by
  `Γ g Stab(p) ↦ Γ • (g • p)`.
* `TauCeti.orbitOfCosetTranslate`: the `𝒢`-orbit a class in `ℋ ⧸ 𝒢.subgroupOf ℋ` translates a
  point into — the index map along which a coset sum is regrouped into an orbit sum.
* `Subgroup.orbitOfRightCoset`: for a subgroup `Γ` and a point `v`, the map `Γ g ↦ Γ (g • v)`
  from right cosets of `Γ` to `Γ`-orbits induced by the orbit map of `v`.

## Main statements

* `TauCeti.mem_doubleCoset_iff_mk_mem_orbit`: an element lies in `KsH` exactly when its coset
  lies in the `K`-orbit of `sH`.
* `TauCeti.mem_doubleCoset_range_iff_mk_mem_orbit`: the same for a group acting on `G ⧸ U` through
  a homomorphism to `G`; `TauCeti.stabilizer_quotientGroup_mk_eq_comap` computes the stabilizers,
  and by `TauCeti.inf_stabilizer_quotientGroup_mk_of_le_center` a subgroup acting through the centre
  of `G` meets all of them alike.
* `TauCeti.orbitRel_smul_iff_mem_doubleCoset_stabilizer`: the same for an arbitrary action —
  two translates of a point share a `K`-orbit exactly when the translating elements share a
  `K`-`stabilizer` double coset.
* `TauCeti.orbitOfCosetTranslate_eq_iff`: the fibres of that index map are the orbits of
  `stabilizer ℋ p` on `ℋ ⧸ 𝒢.subgroupOf ℋ`, so a fibre count is an orbit-stabiliser count.
* `TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset`: that count, carried out —
  the fibre size times the order of the stabiliser of the class inside `stabilizer ℋ p` is the
  order of `stabilizer ℋ p`.
* `TauCeti.orbitOfCosetTranslate_smul`: translating the point by `u ∈ ℋ` translates the coset
  argument by `u⁻¹`, so a sum over the cosets depends only on the `ℋ`-orbit of the point.
* `TauCeti.card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit`: the multiplicity identity
  behind regrouping a sum over `ℋ ⧸ 𝒢.subgroupOf ℋ` into a sum over `𝒢`-orbits — the fibre size
  times the stabiliser order on the orbit is `|stabilizer ℋ p|`, with
  `TauCeti.card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul` its form at a chosen
  representative. Stated multiplicatively, so it holds also when the stabilisers are infinite
  (`Nat.card = 0`).
* `TauCeti.card_fiber_orbitOfCosetTranslate_eq_relIndex`: the fibre size itself, as the relative
  index of the stabilisers of the translate `h⁻¹ • p` in `𝒢` and in `ℋ`; this determines the
  fibre also when the stabilisers are infinite.
* `Subgroup.ncard_fiber_orbitOfRightCoset_eq_relIndex`: the fibre of `Subgroup.orbitOfRightCoset`
  over the orbit of `x ∈ G • v` has `Γ.relIndex (stabilizer G x)` elements, the right-coset
  counterpart of `TauCeti.card_fiber_orbitOfCosetTranslate_eq_relIndex` taken in `G` itself.
* `TauCeti.preimage_orbit_eq_doubleCoset`: the double coset `KsH` is the preimage of the
  `K`-orbit of `sH`.
* `TauCeti.card_doubleCosetQuotient_eq_card_orbitQuotient`: the two sides of that bijection have
  the same cardinality.
* `TauCeti.mem_orbit_iff_inv_mem_doubleCoset`: `(yH, K)` lies in the orbit of `(H, gK)` exactly
  when `y⁻¹ ∈ H g K`; `TauCeti.mk_mem_orbit_iff_inv_mul_mem_doubleCoset` is the same for a general
  pair `(xH, yK)`, with `x⁻¹ y` in place of `y⁻¹`, and
  `TauCeti.mk_one_mem_orbit_iff_mem_doubleCoset` specialises it to `(H, yK)` and `y ∈ H g K`.
* `TauCeti.doubleCoset_eq_iUnion_op_out_inv_smul`: the inverses `t.out⁻¹` of representatives of
  the left cosets `t` with `t.out⁻¹ ∈ H g K` represent the right cosets of `H` in `H g K`, without
  repetition by `QuotientGroup.op_out_inv_smul_injective`.
* `TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group`:
  Burnside's lemma read through that bijection,
  `∑ g, |(G ⧸ H)^g| * |(G ⧸ K)^g| = #(H \ G / K) * |G|`.

## Implementation notes

Mathlib's `DoubleCoset.Quotient (H : Set G) K` takes the two subgroups as sets, and its
representatives multiply as `h * a * k`. The bijection below is built from the slice map
`g ↦ orbit of (H, gK)`, which is surjective because `a • (H, a⁻¹bK) = (aH, bK)`, and injective
because the pair `(aH, bK)` determines `H a⁻¹ b K`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 7.3.
-/

public section

open MulAction

namespace TauCeti

variable {G : Type*} [Group G]

section HomAction

/-! ### Actions through a homomorphism

A group `Γ` acts on the cosets `G ⧸ U` through a homomorphism `φ : Γ →* G` when
`γ • gU = φ(γ) g U`. The hypothesis `hφ` below says this for a given action. -/

variable {Γ : Type*} [Group Γ] (φ : Γ →* G) {U : Subgroup G} [MulAction Γ (G ⧸ U)]
  (hφ : ∀ (γ : Γ) (g : G), γ • (g : G ⧸ U) = ((φ γ * g : G) : G ⧸ U))

include hφ

/-- If `Γ` acts on `G ⧸ U` through `φ`, the double coset `φ(Γ) s U` consists exactly of those `x`
whose class in `G ⧸ U` lies in the `Γ`-orbit of the class of `s`. -/
theorem mem_doubleCoset_range_iff_mk_mem_orbit {s x : G} :
    x ∈ DoubleCoset.doubleCoset s (φ.range : Set G) (U : Set G) ↔
      (x : G ⧸ U) ∈ orbit Γ (s : G ⧸ U) := by
  simp only [DoubleCoset.mem_doubleCoset, mem_orbit_iff, hφ, QuotientGroup.eq, SetLike.mem_coe,
    MonoidHom.mem_range, exists_exists_eq_and]
  exact exists_congr fun γ ↦
    ⟨by rintro ⟨u, hu, rfl⟩; simpa [mul_assoc] using hu, fun h ↦ ⟨_, h, by group⟩⟩

/-- If `Γ` acts on `G ⧸ U` through `φ`, two cosets `xU` and `yU` lie in one `Γ`-orbit exactly when
`x` and `y` lie in one double coset of `φ(Γ)` and `U`. -/
theorem orbitRel_mk_eq_iff_doubleCoset_mk_range_eq {x y : G} :
    (Quotient.mk'' (x : G ⧸ U) : orbitRel.Quotient Γ (G ⧸ U)) = Quotient.mk'' (y : G ⧸ U) ↔
      DoubleCoset.mk φ.range U x = DoubleCoset.mk φ.range U y := by
  rw [Quotient.eq'', orbitRel_apply, ← mem_doubleCoset_range_iff_mk_mem_orbit φ hφ,
    DoubleCoset.mem_doubleCoset, eq_comm (a := DoubleCoset.mk _ _ x), DoubleCoset.eq]
  simp only [SetLike.mem_coe]

/-- **Orbits on `G ⧸ U` are double cosets.** If `Γ` acts on `G ⧸ U` through `φ`, its orbits are the
double cosets `φ(Γ) \ G / U`, by `φ(Γ) g U ↦ Γ • gU`. -/
noncomputable def doubleCosetRangeEquivOrbitRelQuotient :
    DoubleCoset.Quotient (φ.range : Set G) U ≃ orbitRel.Quotient Γ (G ⧸ U) :=
  .ofBijective
    (Quotient.lift (fun g ↦ Quotient.mk'' (g : G ⧸ U)) fun _ _ h ↦
      (orbitRel_mk_eq_iff_doubleCoset_mk_range_eq φ hφ).2 (Quotient.sound h))
    ⟨by rintro ⟨x⟩ ⟨y⟩ h; exact (orbitRel_mk_eq_iff_doubleCoset_mk_range_eq φ hφ).1 h,
      by rintro ⟨⟨x⟩⟩; exact ⟨DoubleCoset.mk _ _ x, rfl⟩⟩

/-- The double coset of `g` corresponds to the orbit of the coset `gU`. (Not a simp lemma: simp
rewrites the coercion of the range of `φ` in the type of double cosets.) -/
theorem doubleCosetRangeEquivOrbitRelQuotient_mk (g : G) :
    doubleCosetRangeEquivOrbitRelQuotient φ hφ (DoubleCoset.mk φ.range U g) =
      Quotient.mk'' (g : G ⧸ U) :=
  (rfl)

/-- The orbit of the coset `gU` corresponds to the double coset of `g`. (Not a simp lemma, for the
same reason as `TauCeti.doubleCosetRangeEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetRangeEquivOrbitRelQuotient_symm_mk (g : G) :
    (doubleCosetRangeEquivOrbitRelQuotient φ hφ).symm (Quotient.mk'' (g : G ⧸ U)) =
      DoubleCoset.mk φ.range U g :=
  (Equiv.symm_apply_eq _).2 (doubleCosetRangeEquivOrbitRelQuotient_mk φ hφ g).symm

open scoped Pointwise in
/-- If `Γ` acts on `G ⧸ U` through `φ`, the stabilizer of the coset `gU` is the preimage under `φ`
of the conjugate `gUg⁻¹`. -/
theorem stabilizer_quotientGroup_mk_eq_comap (g : G) :
    stabilizer Γ (g : G ⧸ U) = (MulAut.conj g • U).comap φ := by
  ext γ
  rw [mem_stabilizer_iff, hφ, Subgroup.mem_comap, ← stabilizer_quotientGroup_mk,
    mem_stabilizer_iff, Quotient.smul_coe, smul_eq_mul]

/-- **Subgroups acting through the centre meet all coset stabilizers alike.** If `Γ` acts on `G ⧸ U`
through `φ`, and `φ` sends the subgroup `N` of `Γ` into the centre of `G`, then `N` meets the
stabilizer of every coset `gU` in the same subgroup `N ⊓ U.comap φ`. -/
theorem inf_stabilizer_quotientGroup_mk_of_le_center {N : Subgroup Γ}
    (hN : N ≤ (Subgroup.center G).comap φ) (g : G) :
    N ⊓ stabilizer Γ (g : G ⧸ U) = N ⊓ U.comap φ := by
  ext γ
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_stabilizer_iff, hφ, eq_comm, QuotientGroup.eq,
    Subgroup.mem_comap]
  refine and_congr_right fun hγ ↦ ?_
  rw [← Subgroup.mem_center_iff.1 (hN hγ) g, inv_mul_cancel_left]

end HomAction

section SingleCoset

/-- The double coset `KsH` consists exactly of those `x` whose class in `G ⧸ H` lies in the
`K`-orbit of the class of `s`. -/
@[simp]
theorem mem_doubleCoset_iff_mk_mem_orbit (s : G) (H K : Subgroup G) {x : G} :
    x ∈ DoubleCoset.doubleCoset s (K : Set G) (H : Set G) ↔
      ((x : G ⧸ H)) ∈ orbit K ((s : G ⧸ H)) := by
  -- `K` acts on `G ⧸ H` through `Subgroup.subtype K` (`MulAction.mulLeftCosetsCompSubtypeVal`),
  -- so `Subgroup.smul_def` is what turns a `K`-translate back into a `G`-translate.
  have h := mem_doubleCoset_range_iff_mk_mem_orbit K.subtype (U := H) (s := s) (x := x)
    fun k g ↦ by rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, Subgroup.subtype_apply]
  rwa [Subgroup.range_subtype] at h

/-- The double coset `KsH` is the preimage, under `G → G ⧸ H`, of the `K`-orbit of the coset `sH`.
So the partition of `G` into `K`-`H` double cosets is the partition of `G ⧸ H` into `K`-orbits. -/
theorem preimage_orbit_eq_doubleCoset (s : G) (H K : Subgroup G) :
    QuotientGroup.mk ⁻¹' (orbit K ((s : G ⧸ H)))
      = DoubleCoset.doubleCoset s (K : Set G) (H : Set G) :=
  Set.ext fun _ => (mem_doubleCoset_iff_mk_mem_orbit s H K).symm

end SingleCoset

section Orbits

variable (H K : Subgroup G)

/-- The orbit of the pair of cosets `(H, gK)` under the diagonal action of `G` on
`(G ⧸ H) × (G ⧸ K)`. Every orbit is of this form, and `doubleCosetOrbit_eq_iff` says that the
double coset `HgK` is a complete invariant of it. -/
def doubleCosetOrbit (g : G) : orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) :=
  Quotient.mk'' (((1 : G) : G ⧸ H), ((g : G) : G ⧸ K))

variable {H K}

/-- Two points of the slice `{(H, gK) | g : G}` lie in the same orbit exactly when their labels
lie in the same double coset. -/
@[simp]
theorem doubleCosetOrbit_eq_iff {a b : G} :
    doubleCosetOrbit H K a = doubleCosetOrbit H K b ↔
      DoubleCoset.mk H K a = DoubleCoset.mk H K b := by
  rw [doubleCosetOrbit, doubleCosetOrbit, Quotient.eq'', eq_comm, DoubleCoset.eq]
  constructor
  · rintro ⟨g, hg⟩
    rw [Prod.ext_iff] at hg
    obtain ⟨hg₁, hg₂⟩ := hg
    have hgH : g ∈ H := by simpa using H.inv_mem (QuotientGroup.eq.mp hg₁)
    refine ⟨g, hgH, (g * b)⁻¹ * a, QuotientGroup.eq.mp hg₂, ?_⟩
    simp [mul_assoc]
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, ?_⟩
    rw [Prod.ext_iff]
    exact ⟨QuotientGroup.eq.mpr (by simpa using H.inv_mem hh),
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk)⟩

/-- `(yH, K)` lies in the orbit of `(H, gK)` exactly when `y⁻¹ ∈ H g K`. -/
theorem mem_orbit_iff_inv_mem_doubleCoset (g y : G) :
    ((y : G ⧸ H), ((1 : G) : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      y⁻¹ ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  simp only [mem_orbit_iff, Prod.smul_mk, Quotient.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq,
    QuotientGroup.eq, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨k, hky, hkg⟩
    refine ⟨(k⁻¹ * y)⁻¹, inv_mem hky, (k * g)⁻¹, ?_, by group⟩
    simpa using hkg
  · rintro ⟨a, ha, b, hb, hy⟩
    refine ⟨b⁻¹ * g⁻¹, ?_, ?_⟩
    · rw [← inv_inv y, hy]
      simpa [mul_assoc] using inv_mem ha
    · simpa [mul_assoc] using hb

/-- `(xH, yK)` lies in the orbit of `(H, gK)` exactly when `x⁻¹ y ∈ H g K`. -/
theorem mk_mem_orbit_iff_inv_mul_mem_doubleCoset (g x y : G) :
    ((x : G ⧸ H), (y : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      x⁻¹ * y ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  have hxy : ((x : G ⧸ H), (y : G ⧸ K)) = y • (((y⁻¹ * x : G) : G ⧸ H), ((1 : G) : G ⧸ K)) := by
    simp [Prod.smul_mk, Quotient.smul_mk, smul_eq_mul]
  rw [hxy, ← orbit_eq_iff, orbit_smul, orbit_eq_iff, mem_orbit_iff_inv_mem_doubleCoset,
    mul_inv_rev, inv_inv]

/-- `(H, yK)` lies in the orbit of `(H, gK)` exactly when `y ∈ H g K`. -/
theorem mk_one_mem_orbit_iff_mem_doubleCoset (g y : G) :
    (((1 : G) : G ⧸ H), (y : G ⧸ K)) ∈ orbit G (((1 : G) : G ⧸ H), (g : G ⧸ K)) ↔
      y ∈ DoubleCoset.doubleCoset g (H : Set G) K := by
  rw [mk_mem_orbit_iff_inv_mul_mem_doubleCoset, inv_one, one_mul]

variable (H K)

/-- **Double cosets are orbits.** The double cosets `H \ G / K` are in bijection with the orbits
of `G` acting diagonally on `(G ⧸ H) × (G ⧸ K)`, the double coset of `g` corresponding to the
orbit of `(H, gK)`. -/
noncomputable def doubleCosetEquivOrbitQuotient :
    DoubleCoset.Quotient (H : Set G) K ≃ orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K)) :=
  Equiv.ofBijective
    (Quotient.lift (doubleCosetOrbit H K)
      fun _ _ hab => doubleCosetOrbit_eq_iff.mpr (Quotient.sound hab))
    ⟨by
      refine fun x y => Quotient.inductionOn₂ x y fun a b hab => ?_
      exact doubleCosetOrbit_eq_iff.mp hab, by
      refine fun x => Quotient.inductionOn x fun p => ?_
      obtain ⟨x, y⟩ := p
      refine QuotientGroup.induction_on x fun a => QuotientGroup.induction_on y fun b => ?_
      refine ⟨DoubleCoset.mk H K (a⁻¹ * b), Quotient.sound ⟨a⁻¹, ?_⟩⟩
      rw [Prod.ext_iff]
      exact ⟨by simp, by simp⟩⟩

@[simp]
theorem doubleCosetEquivOrbitQuotient_apply_mk (g : G) :
    doubleCosetEquivOrbitQuotient H K (DoubleCoset.mk H K g) = doubleCosetOrbit H K g :=
  -- The parentheses keep this out of `@[defeq]` inference: the proof is `rfl`, but the two sides
  -- are only definitionally equal after unfolding the (unexposed) definitions above.
  (rfl)

/-- The number of double cosets `H \ G / K` is the number of orbits of `G` on
`(G ⧸ H) × (G ⧸ K)`. -/
theorem card_doubleCosetQuotient_eq_card_orbitQuotient :
    Nat.card (DoubleCoset.Quotient (H : Set G) K) =
      Nat.card (orbitRel.Quotient G ((G ⧸ H) × (G ⧸ K))) :=
  Nat.card_congr (doubleCosetEquivOrbitQuotient H K)


section ClassSet

variable (Γ J : Subgroup G)

/-- Two cosets `g⁻¹ Γ` and `h⁻¹ Γ` lie in one `J`-orbit exactly when `g` and `h` lie in one
double coset `Γ g J`. -/
theorem orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq {g h : G} :
    (Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ) : orbitRel.Quotient J (G ⧸ Γ)) =
        Quotient.mk'' ((h⁻¹ : G) : G ⧸ Γ) ↔
      DoubleCoset.mk Γ J g = DoubleCoset.mk Γ J h := by
  rw [Quotient.eq'', orbitRel_apply, ← mem_doubleCoset_iff_mk_mem_orbit,
    DoubleCoset.mem_doubleCoset, DoubleCoset.eq]
  constructor
  · rintro ⟨u, hu, γ, hγ, h'⟩
    exact ⟨γ, hγ, u, hu, by rw [← inv_inv g, h']; group⟩
  · rintro ⟨γ, hγ, u, hu, h'⟩
    exact ⟨u, hu, γ, hγ, by rw [h']; group⟩

/-- **The class set as an orbit space.** The double coset space `Γ \ G / J` is the orbit space of
`J` acting on the left cosets `G ⧸ Γ`, by `Γ g J ↦ J • g⁻¹ Γ`. -/
noncomputable def doubleCosetQuotientEquivOrbitRelQuotient :
    DoubleCoset.Quotient (Γ : Set G) J ≃ orbitRel.Quotient J (G ⧸ Γ) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ)) fun _ _ h ↦
      (orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq Γ J).mpr (Quotient.sound h))
    ⟨fun p q ↦ by
      induction p using Quotient.inductionOn with | h g => ?_
      induction q using Quotient.inductionOn with | h h => ?_
      exact (orbitRel_mk_inv_eq_iff_doubleCoset_mk_eq Γ J).mp,
    fun p ↦ by
      induction p using Quotient.inductionOn with | h x => ?_
      induction x using QuotientGroup.induction_on with | H g => ?_
      exact ⟨DoubleCoset.mk Γ J g⁻¹, by simp [DoubleCoset.mk]⟩⟩

@[simp]
theorem doubleCosetQuotientEquivOrbitRelQuotient_mk (g : G) :
    doubleCosetQuotientEquivOrbitRelQuotient Γ J (DoubleCoset.mk Γ J g) =
      Quotient.mk'' ((g⁻¹ : G) : G ⧸ Γ) :=
  (rfl)

@[simp]
theorem doubleCosetQuotientEquivOrbitRelQuotient_symm_mk (g : G) :
    (doubleCosetQuotientEquivOrbitRelQuotient Γ J).symm (Quotient.mk'' (g : G ⧸ Γ)) =
      DoubleCoset.mk Γ J g⁻¹ := by
  rw [Equiv.symm_apply_eq, doubleCosetQuotientEquivOrbitRelQuotient_mk, inv_inv]

/-- **Exchanging the acting subgroup and the subgroup divided out.** The orbits of `J` on the
cosets `G ⧸ Γ` correspond to the orbits of `Γ` on the cosets `G ⧸ J`, the orbit of `gΓ` going to
the orbit of `g⁻¹J`: both orbit spaces are double coset spaces, `Γ \ G / J` and `J \ G / Γ`, which
inversion exchanges (`DoubleCoset.quotientInvEquiv`). -/
noncomputable def orbitRelQuotientEquivOrbitRelQuotient :
    orbitRel.Quotient J (G ⧸ Γ) ≃ orbitRel.Quotient Γ (G ⧸ J) :=
  (doubleCosetQuotientEquivOrbitRelQuotient Γ J).symm.trans
    ((DoubleCoset.quotientInvEquiv Γ J).trans (doubleCosetQuotientEquivOrbitRelQuotient J Γ))

/-- The orbit of `gΓ` under `J` goes to the orbit of `g⁻¹J` under `Γ`. -/
@[simp]
theorem orbitRelQuotientEquivOrbitRelQuotient_mk (g : G) :
    orbitRelQuotientEquivOrbitRelQuotient Γ J (Quotient.mk'' (g : G ⧸ Γ)) =
      Quotient.mk'' ((g⁻¹ : G) : G ⧸ J) := by
  simp [orbitRelQuotientEquivOrbitRelQuotient]

end ClassSet

section RightCosets

open scoped Pointwise

variable {H K}

/-- If `S` is the set of left cosets `t` with `t.out⁻¹ ∈ H g K`, the inverses `t.out⁻¹` represent
the right cosets of `H` in `H g K`. -/
theorem doubleCoset_eq_iUnion_op_out_inv_smul (g : G) {S : Set (G ⧸ H)}
    (hS : ∀ t : G ⧸ H, t ∈ S ↔ (t.out⁻¹ : G) ∈ DoubleCoset.doubleCoset g (H : Set G) K) :
    DoubleCoset.doubleCoset g (H : Set G) K =
      ⋃ t : S, MulOpposite.op (((t : G ⧸ H).out)⁻¹ : G) • (H : Set G) := by
  ext x
  simp only [Set.mem_iUnion, mem_rightCoset_iff, inv_inv, SetLike.mem_coe]
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H x⁻¹
    refine ⟨⟨((x⁻¹ : G) : G ⧸ H), (hS _).2 ?_⟩, ?_⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 hx
      refine DoubleCoset.mem_doubleCoset.2
        ⟨(u : G)⁻¹ * a, mul_mem (inv_mem u.property) ha, b, hb, ?_⟩
      rw [hu, hab]
      group
    · simp only [hu, mul_inv_cancel_left]
      exact u.property
  · rintro ⟨⟨t, ht⟩, hxt⟩
    obtain ⟨a, ha, b, hb, hab⟩ := DoubleCoset.mem_doubleCoset.1 ((hS t).1 ht)
    refine DoubleCoset.mem_doubleCoset.2 ⟨x * t.out * a, mul_mem hxt ha, b, hb, ?_⟩
    have hx : x = x * t.out * (t.out)⁻¹ := by group
    rw [hab] at hx
    simpa [mul_assoc] using hx

end RightCosets

section GeneralAction

variable {α : Type*} [MulAction G α]

/-- **Two translates of a point lie in one `K`-orbit exactly when the translating elements lie
in one double coset.** For `K ≤ G` acting on `α` and a point `p`, the `K`-orbits inside the
`G`-orbit of `p` are indexed by the `K`-`stabilizer G p` double cosets.

This is the companion of `mem_doubleCoset_iff_mk_mem_orbit` for an arbitrary action rather than
the action on `G ⧸ H`: taking `H = stabilizer G p` there and transporting along
`MulAction.orbitEquivQuotientStabilizer` gives the same statement. -/
theorem orbitRel_smul_iff_mem_doubleCoset_stabilizer (K : Subgroup G) (p : α) (x y : G) :
    orbitRel K α (x • p) (y • p) ↔
      x ∈ DoubleCoset.doubleCoset y (K : Set G) (stabilizer G p : Set G) := by
  rw [orbitRel_apply, mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : G), k.property, y⁻¹ * ((k : G)⁻¹ * x), ?_, by simp [mul_assoc]⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, mul_smul, ← hk, Subgroup.smul_def,
      inv_smul_smul, inv_smul_smul]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [Subgroup.smul_def, mul_smul, mul_smul, mem_stabilizer_iff.mp (SetLike.mem_coe.mp hb)]

/-- **The orbits of a subgroup inside one orbit are double cosets**: for `Γ ≤ G` and a point `p`,
the double cosets `Γ \ G / stabilizer G p` are the `Γ`-orbits on the `G`-orbit of `p`, by
`Γ g Stab(p) ↦ Γ • (g • p)`. -/
noncomputable def _root_.Subgroup.doubleCosetStabilizerEquivOrbitRelQuotient
    (Γ : Subgroup G) (p : α) :
    DoubleCoset.Quotient (Γ : Set G) (stabilizer G p : Set G) ≃
      orbitRel.Quotient Γ (orbit G p) :=
  (Quotient.congrRight fun a b ↦ by
    have h : orbitRel Γ (orbit G p) ⟨b • p, mem_orbit p b⟩ ⟨a • p, mem_orbit p a⟩ ↔
        orbitRel Γ α (b • p) (a • p) :=
      (orbitRel.Quotient.mem_subgroup_orbit_iff (H := Γ)
        (x := (Quotient.mk'' p : orbitRel.Quotient G α))
        (a := ⟨b • p, mem_orbit p b⟩) (b := ⟨a • p, mem_orbit p a⟩)).symm
    rw [DoubleCoset.rel_iff, Setoid.ker_def, Quotient.eq'', Setoid.comm']
    rw [h, orbitRel_smul_iff_mem_doubleCoset_stabilizer, DoubleCoset.mem_doubleCoset]
    simp only [SetLike.mem_coe]).trans
    (Setoid.quotientKerEquivOfSurjective
      (fun g : G ↦ (Quotient.mk'' ⟨g • p, mem_orbit p g⟩ : orbitRel.Quotient Γ (orbit G p)))
      fun q ↦ q.inductionOn fun ⟨_, g, hg⟩ ↦ ⟨g, by subst hg; rfl⟩)

/-- The double coset of `g` corresponds to the `Γ`-orbit of `g • p`. -/
@[simp]
theorem _root_.Subgroup.doubleCosetStabilizerEquivOrbitRelQuotient_mk
    (Γ : Subgroup G) (p : α) (g : G) :
    Γ.doubleCosetStabilizerEquivOrbitRelQuotient p (DoubleCoset.mk Γ (stabilizer G p) g) =
      Quotient.mk'' ⟨g • p, mem_orbit p g⟩ :=
  (rfl)

/-- The `Γ`-orbit of `g • p` corresponds to the double coset of `g`. -/
@[simp]
theorem _root_.Subgroup.doubleCosetStabilizerEquivOrbitRelQuotient_symm_mk
    (Γ : Subgroup G) (p : α) (g : G) :
    (Γ.doubleCosetStabilizerEquivOrbitRelQuotient p).symm
        (Quotient.mk'' ⟨g • p, mem_orbit p g⟩) = DoubleCoset.mk Γ (stabilizer G p) g := by
  rw [Equiv.symm_apply_eq, Subgroup.doubleCosetStabilizerEquivOrbitRelQuotient_mk]

/-- **The `𝒢`-orbit that a coset translates a point into.** For `𝒢 ≤ ℋ ≤ G` acting on `α` and a
point `p`, a class in `ℋ ⧸ 𝒢.subgroupOf ℋ` determines the `𝒢`-orbit of `h⁻¹ • p`, independently
of the representative `h`.

Well-definedness is the content: another representative is `h * g` with `g ∈ 𝒢`, and
`(h * g)⁻¹ • p = g⁻¹ • (h⁻¹ • p)` lies in the same `𝒢`-orbit. This is the index map along which
a sum over the coset space `ℋ ⧸ 𝒢.subgroupOf ℋ` is regrouped into a sum over `𝒢`-orbits, with
`orbitRel_smul_iff_mem_doubleCoset_stabilizer` identifying its fibres as double cosets. -/
noncomputable def orbitOfCosetTranslate {𝒢 ℋ : Subgroup G} (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitRel.Quotient 𝒢 α :=
  Quotient.liftOn' q (fun h ↦ Quotient.mk'' ((h : G)⁻¹ • p))
    fun a b hab ↦ by
      refine Quotient.sound' ?_
      rw [orbitRel_apply, mem_orbit_iff]
      exact ⟨⟨(a : G)⁻¹ * (b : G),
        (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))⟩, by
        simp [Subgroup.smul_def, mul_smul]⟩

/-- Evaluating `orbitOfCosetTranslate` on the class of `h` gives the orbit of `h⁻¹ • p`. -/
-- The two sides are the same term after `Quotient.liftOn'` reduces on a representative. The
-- definition is deliberately not `@[expose]`d, so the parentheses in `(rfl)` keep the
-- definitional step inside this module and leave this lemma as the whole interface for importers.
@[simp]
theorem orbitOfCosetTranslate_mk {𝒢 ℋ : Subgroup G} (p : α) (h : ℋ) :
    orbitOfCosetTranslate (𝒢 := 𝒢) p (⟦h⟧ : ℋ ⧸ 𝒢.subgroupOf ℋ) = Quotient.mk'' ((h : G)⁻¹ • p) :=
  (rfl)

/-- Translating the base point by `u ∈ ℋ` translates the coset argument of
`orbitOfCosetTranslate` by `u⁻¹`. -/
theorem orbitOfCosetTranslate_smul {𝒢 ℋ : Subgroup G} (u : ℋ) (p : α)
    (c : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitOfCosetTranslate (𝒢 := 𝒢) (u • p) c = orbitOfCosetTranslate p (u⁻¹ • c) := by
  induction c using QuotientGroup.induction_on with
  | H k =>
    rw [MulAction.Quotient.smul_mk, orbitOfCosetTranslate_mk, orbitOfCosetTranslate_mk]
    simp [Subgroup.smul_def, mul_smul]

/-- **The fibres of `orbitOfCosetTranslate` are the `stabilizer ℋ p`-orbits.** Two classes have
the same image exactly when they lie in one orbit of the stabilizer of `p`, acting on the coset
space by left translation.

This is the fibre description the definition exists for: it turns a fibre of that index map into
an orbit, so that a fibre count becomes an orbit-stabiliser count via
`MulAction.index_stabilizer`.

`hle : 𝒢 ≤ ℋ` is what puts the translating element back inside `ℋ`: the witness
`orbitRel_smul_iff_mem_doubleCoset_stabilizer` produces lies in `𝒢`, and the stabilising factor
is an element of `ℋ` only once `𝒢` is. -/
theorem orbitOfCosetTranslate_eq_iff {𝒢 ℋ : Subgroup G} (hle : 𝒢 ≤ ℋ) (p : α)
    (q r : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    orbitOfCosetTranslate p q = orbitOfCosetTranslate (𝒢 := 𝒢) p r ↔
      q ∈ MulAction.orbit (stabilizer ℋ p) r := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    induction r using QuotientGroup.induction_on with
    | H b =>
      rw [orbitOfCosetTranslate_mk, orbitOfCosetTranslate_mk, Quotient.eq'',
        orbitRel_smul_iff_mem_doubleCoset_stabilizer, DoubleCoset.mem_doubleCoset, mem_orbit_iff]
      constructor
      · rintro ⟨x, hx, y, hy, hr⟩
        -- `y` lies in `ℋ`: solving `hr` gives `y = b * x⁻¹ * a⁻¹`, and `𝒢 ≤ ℋ` puts `x` there
        have hyH : y ∈ ℋ := by
          have hy2 : y = (b : G) * x⁻¹ * (a : G)⁻¹ := by rw [hr]; simp [mul_assoc]
          exact hy2 ▸ mul_mem (mul_mem b.property (inv_mem (hle (SetLike.mem_coe.1 hx))))
              (inv_mem a.property)
        have ha : (a : G) = y⁻¹ * (b : G) * x⁻¹ := by
          rw [← inv_inv (a : G), hr]; simp [mul_assoc]
        refine ⟨⟨(⟨y, hyH⟩ : ℋ)⁻¹, inv_mem ((Subgroup.mem_subgroupOf (H := stabilizer G p)).2
          (SetLike.mem_coe.1 hy))⟩, ?_⟩
        -- the action is left translation (the idiom at `mem_doubleCoset_iff_mk_mem_orbit`), so
        -- the goal is a coset equality, with witness `x⁻¹`
        rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
          Subgroup.mem_subgroupOf]
        have hval : ((((⟨y, hyH⟩ : ℋ)⁻¹ * b)⁻¹ * a : ℋ) : G) = x⁻¹ := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv, ha]
          simp [mul_assoc]
        exact hval ▸ SetLike.mem_coe.1 (inv_mem hx)
      · rintro ⟨s, hs⟩
        rw [Subgroup.smul_def, Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
          Subgroup.mem_subgroupOf] at hs
        refine ⟨(((((s : ℋ) * b)⁻¹ * a : ℋ)⁻¹ : ℋ) : G), SetLike.mem_coe.2 (inv_mem hs),
          ((s : ℋ) : G)⁻¹,
          SetLike.mem_coe.2 (inv_mem ((Subgroup.mem_subgroupOf (H
              := stabilizer G p)).1 s.property)), ?_⟩
        rw [Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul]
        simp [mul_assoc]

/-- The fibre of `orbitOfCosetTranslate` through `q` is the `stabilizer ℋ p`-orbit of `q`, so it
has as many elements as that orbit. -/
private theorem card_fiber_orbitOfCosetTranslate_eq_ncard_orbit {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} = (orbit (stabilizer ℋ p) q).ncard := by
  have hset : {r : ℋ ⧸ 𝒢.subgroupOf ℋ | orbitOfCosetTranslate p r =
      orbitOfCosetTranslate (𝒢 := 𝒢) p q} = orbit (stabilizer ℋ p) q :=
    Set.ext fun r => orbitOfCosetTranslate_eq_iff hle p r _
  -- `Set.coe_ofPred` is the subtype/`Set.Elem` step; spelling it out keeps the proof off the
  -- unstated defeq, which has already been renamed once upstream (`Set.coe_setOf`)
  rw [← hset, ← Nat.card_coe_set_eq, Set.coe_ofPred]

/-- **The fibre size as an index.** The number of coset classes that translate `p` into the same
orbit as `q` does is the index of the stabiliser of `q` inside `stabilizer ℋ p`.

`q` ranges over arbitrary classes, and no finiteness is assumed: unlike the multiplicative form
`card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset` below, this determines the fibre size
even when the stabilisers are infinite. For a chosen representative, see
`card_fiber_orbitOfCosetTranslate_eq_relIndex`. -/
theorem card_fiber_orbitOfCosetTranslate_eq_index_stabilizer {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} = (stabilizer (stabilizer ℋ p) q).index := by
  rw [card_fiber_orbitOfCosetTranslate_eq_ncard_orbit hle, index_stabilizer]

/-- **Orbit-stabiliser for the fibres of `orbitOfCosetTranslate`.** The number of coset classes
that translate `p` into the same orbit as `q` does, times the order of the stabiliser of `q`
inside `stabilizer ℋ p`, is the order of `stabilizer ℋ p`.

`q` ranges over arbitrary classes rather than classes of a chosen representative, so a consumer
already holding a class can apply this directly, with no `QuotientGroup.induction_on` step and no
representative to discharge afterwards. Use `..._inv_smul` below when a representative is what is
in hand instead.

Carries no finiteness hypothesis, and holds verbatim in the infinite case under `Nat.card`'s
convention that an infinite type has cardinality `0` — so it may be used without first
establishing that any of the three groups is finite. -/
theorem card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} *
      Nat.card (stabilizer (↥(stabilizer ℋ p)) q) = Nat.card (stabilizer ℋ p) := by
  rw [card_fiber_orbitOfCosetTranslate_eq_ncard_orbit hle, ← MulAction.index_stabilizer,
    Subgroup.index_mul_card]

/-- **The multiplicity identity at a chosen representative.** For `h : ℋ`, the number of coset
classes translating `p` into the same orbit as the class of `h` does, times the order of the
stabiliser of the translate `h⁻¹ • p` **inside `𝒢`**, is the order of the stabiliser of `p`
**inside `ℋ`**.

The orbit-indexed form, which is what a consumer summing over orbits wants, is
`card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit` below.

This is the form to reach for when a representative `h : ℋ` is what is in hand rather than a
class, and when the stabiliser weight is wanted in `𝒢` itself rather than in `𝒢.subgroupOf ℋ` —
the shape a coset-indexed sum over `𝒢`-stabilisers needs. For an arbitrary class, and for the
weight in `𝒢.subgroupOf ℋ`, use
`card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset` above. -/
theorem card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (h : ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))} *
      Nat.card (stabilizer 𝒢 ((h : ℋ)⁻¹ • p)) = Nat.card (stabilizer ℋ p) := by
  rw [← card_stabilizer_subgroupOf hle, ← card_stabilizer_coset_eq_card_stabilizer_inv_smul,
    card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_coset hle]

open scoped Pointwise in
/-- **The fibre size as a relative index.** The representative specialisation of
`card_fiber_orbitOfCosetTranslate_eq_index_stabilizer`: for `h : ℋ`, the number of coset classes
translating `p` into the same `𝒢`-orbit as the class of `h` is the relative index of `𝒢` in the
stabiliser of the translate `h⁻¹ • p` in `ℋ`, that is,
`[stabilizer ℋ (h⁻¹ • p) : stabilizer 𝒢 (h⁻¹ • p)]`.

The multiplicative identity `card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul`
degenerates to `0 = 0` when the stabilisers are infinite; this form determines the fibre size in
every case, for instance for the infinite cyclic stabilisers of cusps of Fuchsian groups. -/
theorem card_fiber_orbitOfCosetTranslate_eq_relIndex {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (h : ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))} =
      (𝒢.subgroupOf ℋ).relIndex (stabilizer ℋ (h⁻¹ • p)) := by
  -- orbit-stabiliser, then conjugate the stabiliser `h (𝒢 ∩ ℋ) h⁻¹` of the class back by `h⁻¹`
  calc _ = (stabilizer (stabilizer ℋ p) ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))).index :=
        card_fiber_orbitOfCosetTranslate_eq_index_stabilizer hle p _
    _ = (MulAut.conj h • 𝒢.subgroupOf ℋ).relIndex (stabilizer ℋ p) := by
        rw [← stabilizer_quotientGroup_mk, Subgroup.relIndex, stabilizer_subgroupOf]
    _ = _ := by
        rw [← Subgroup.relIndex_pointwise_smul (MulAut.conj h)⁻¹, inv_smul_smul]
        congr 1
        ext x
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, mem_stabilizer_iff,
          mem_stabilizer_iff, MulAut.smul_def, MulAut.conj_apply, mul_smul, mul_smul,
          smul_eq_iff_eq_inv_smul]

/-- **The orbit-indexed form**, which is the one a consumer wants: the weight is
`TauCeti.cardStabilizerOnOrbit`, a function of the orbit rather than of a representative.

A sum over `MulAction.orbitRel.Quotient 𝒢 α` weights each orbit once, and in a sum such as
`Σ_P (1/e_P)` the weight `e_P` is read off the orbit, so a use site holding a class `q` can apply
this directly instead of doing `QuotientGroup.induction_on` and rewriting the order into orbit form
by hand. -/
theorem card_fiber_orbitOfCosetTranslate_mul_cardStabilizerOnOrbit {𝒢 ℋ : Subgroup G}
    (hle : 𝒢 ≤ ℋ) (p : α) (q : ℋ ⧸ 𝒢.subgroupOf ℋ) :
    Nat.card {r : ℋ ⧸ 𝒢.subgroupOf ℋ // orbitOfCosetTranslate p r =
        orbitOfCosetTranslate (𝒢 := 𝒢) p q} *
      cardStabilizerOnOrbit (orbitOfCosetTranslate (𝒢 := 𝒢) p q) = Nat.card (stabilizer ℋ p) := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    -- the weight at the class of `h` is the order in `𝒢` at `h⁻¹ • p`; `simp` rather than `rw`
    -- because `QuotientGroup.induction_on` supplies the class as `↑h`, which does not
    -- syntactically match the `⟦h⟧` of `orbitOfCosetTranslate_mk`
    have hw : cardStabilizerOnOrbit (orbitOfCosetTranslate (𝒢 := 𝒢) p
        ((h : ℋ ⧸ 𝒢.subgroupOf ℋ))) = Nat.card (stabilizer 𝒢 ((h : ℋ)⁻¹ • p)) := by
      simp [Subgroup.smul_def]
    rw [hw]
    exact card_fiber_orbitOfCosetTranslate_mul_card_stabilizer_inv_smul hle p h

end GeneralAction

end Orbits

/-- **Double cosets are counted by fixed cosets.** For a finite group `G` and subgroups `H` and
`K`, the sum over `g : G` of the number of cosets of `H` fixed by `g` times the number of cosets
of `K` fixed by `g` is the number of double cosets `H \ G / K`, times the order of `G`. -/
theorem sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group
    [Fintype G] (H K : Subgroup G) :
    ∑ g : G, Nat.card (fixedBy (G ⧸ H) g) * Nat.card (fixedBy (G ⧸ K) g) =
      Nat.card (DoubleCoset.Quotient (H : Set G) K) * Nat.card G := by
  have : Finite G := Finite.of_fintype G
  rw [card_doubleCosetQuotient_eq_card_orbitQuotient]
  exact sum_card_fixedBy_mul_card_fixedBy_eq_card_orbits_mul_card_group (G ⧸ H) (G ⧸ K)

end TauCeti

namespace Subgroup

open QuotientGroup

variable {G α : Type*} [Group G] [MulAction G α]

/-- The map `Γ g ↦ Γ (g • v)` from right cosets of `Γ` to `Γ`-orbits induced by the orbit map
of `v`. -/
def orbitOfRightCoset (Γ : Subgroup G) (v : α) :
    Quotient (rightRel Γ) → orbitRel.Quotient Γ α :=
  Quotient.lift (fun g ↦ Quotient.mk (orbitRel Γ α) (g • v)) fun a b hab ↦ by
    refine Quotient.sound (orbitRel_apply.mpr ⟨⟨a * b⁻¹, ?_⟩, ?_⟩)
    · simpa using inv_mem (rightRel_apply.mp hab)
    · simp [Subgroup.smul_def, mul_smul]

variable {Γ : Subgroup G} {v : α}

/-- `Subgroup.orbitOfRightCoset` sends the coset of `g` to the orbit of `g • v`. -/
@[simp]
theorem orbitOfRightCoset_mk (g : G) :
    Γ.orbitOfRightCoset v (Quotient.mk (rightRel Γ) g) = Quotient.mk (orbitRel Γ α) (g • v) :=
  (rfl)

/-- **The fibre of `Subgroup.orbitOfRightCoset` over the orbit of `x = g • v`** has
`[stabilizer G x : Γ ⊓ stabilizer G x]` elements: the coset of `h * g` for `h` in the stabilizer
of `x` runs through the fibre, and two such cosets agree exactly when the elements of the
stabilizer differ by an element of `Γ`. -/
theorem ncard_fiber_orbitOfRightCoset_eq_relIndex {x : α} (hx : x ∈ orbit G v) :
    (Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) x}).ncard =
      Γ.relIndex (stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hx
  set K := stabilizer G (g • v)
  have hrel : ∀ a b : K, (Quotient.mk (rightRel Γ) ((a : G) * g) =
      Quotient.mk (rightRel Γ) ((b : G) * g)) ↔ rightRel (Γ.subgroupOf K) a b := by
    intro a b
    rw [Quotient.eq, rightRel_apply, rightRel_apply, mem_subgroupOf]
    simp [mul_assoc]
  let ψ : Quotient (rightRel (Γ.subgroupOf K)) → Quotient (rightRel Γ) :=
    Quotient.lift (fun a : K ↦ Quotient.mk (rightRel Γ) ((a : G) * g))
      fun a b hab ↦ (hrel a b).mpr hab
  have hψ : Function.Injective ψ := by
    intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((hrel _ _).mp hcd)
  have hrange : Set.range ψ = Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) (g • v)} := by
    ext c
    induction c using Quotient.inductionOn with
    | h k =>
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, orbitOfRightCoset_mk]
      constructor
      · rintro ⟨d, hd⟩
        induction d using Quotient.inductionOn with
        | h a =>
          -- `ψ` evaluates on the class of `a` by the computation rule of `Quotient.lift`
          have hk : Quotient.mk (rightRel Γ) k = Quotient.mk (rightRel Γ) ((a : G) * g) := hd.symm
          rw [← orbitOfRightCoset_mk, hk, orbitOfRightCoset_mk, mul_smul,
            mem_stabilizer_iff.mp a.property]
      · intro hk
        obtain ⟨γ, hγ⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact hk))
        have ha : (γ : G)⁻¹ * k * g⁻¹ ∈ K := by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul, ← hγ, Subgroup.smul_def,
            inv_smul_smul]
        refine ⟨Quotient.mk _ ⟨_, ha⟩, Quotient.sound (rightRel_apply.mpr ?_)⟩
        simp [mul_assoc]
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hψ, Set.ncard_univ,
    Nat.card_congr (quotientRightRelEquivQuotientLeftRel _), relIndex, index_eq_card]

/-- The fibres of `Subgroup.orbitOfRightCoset` over the orbits of points of `G • v` are
nonempty. -/
theorem nonempty_fiber_orbitOfRightCoset {x : α} (hx : x ∈ orbit G v) :
    (Γ.orbitOfRightCoset v ⁻¹' {Quotient.mk (orbitRel Γ α) x}).Nonempty := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨Quotient.mk _ g, rfl⟩

end Subgroup
