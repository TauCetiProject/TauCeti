/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Coinvariants

/-!
# The coinvariant kernel of a character twist

Let `ρ` be a representation of a monoid `G` on a module `V` over a commutative ring `k`, and let
`χ : G →* kˣ` be a linear character. The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the
submodule of `V` spanned by the elements `ρ g v - χ(g) v`. It is the smallest `G`-stable submodule
`B` of `V` such that `G` acts on `V ⧸ B` through `χ`, so `V ⧸ B` is the largest quotient of `V` on
which `G` acts through `χ`.

## Main results

* `Representation.coinvariantsKer_charTwist_inv_le_iff`: the coinvariant kernel of the twist by
  `χ⁻¹` lies in `B` if and only if `B` contains every `ρ g v - χ(g) v`.
* `Representation.coinvariantsKer_charTwist_inv_eq_span`: it is the span of the elements
  `ρ g v - χ(g) v`.
* `Representation.coinvariantsKer_charTwist_inv_eq_iSup_range`: it is the sum of the ranges of the
  operators `ρ g - χ(g)`.
* `Representation.coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul` and
  `Representation.isLeast_coinvariantsKer_charTwist_inv`: its universal property, in terms of the
  action of `G` on the quotients of `V`.
* `Representation.mem_coinvariantsKer_charTwist_inv_of_apply_eq_smul`: it contains every vector
  which some `ρ g` multiplies by a scalar differing from `χ g` by a unit; over a field, every vector
  fixed by some `ρ g` with `χ g ≠ 1`
  (`Representation.mem_coinvariantsKer_charTwist_inv_of_apply_eq`).
* `Representation.apply_mem_coinvariantsKer_charTwist_inv_iff`: for a normal subgroup `N`, the
  operator `ρ g` carries the kernel for a conjugate of `θ` onto the kernel for `θ`.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {χ : G →* kˣ}

/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` lies in a submodule `B` exactly when
`ρ g v ≡ χ(g) v` modulo `B` for all `g` and `v`. -/
theorem coinvariantsKer_charTwist_inv_le_iff {B : Submodule k V} :
    Coinvariants.ker (charTwist χ⁻¹ ρ) ≤ B ↔ ∀ g v, ρ g v - (χ g : k) • v ∈ B := by
  rw [Coinvariants.ker, Submodule.span_le, Set.range_subset_iff, Prod.forall]
  refine forall₂_congr fun g v ↦ ?_
  rw [SetLike.mem_coe, charTwist_apply_apply, inv_apply,
    ← B.smul_mem_iff_of_isUnit (χ g).isUnit, smul_sub, smul_smul, Units.mul_inv, one_smul]

/-- The elements `ρ g v - χ(g) v` lie in the coinvariant kernel of the twist of `ρ` by `χ⁻¹`. -/
theorem apply_sub_smul_mem_coinvariantsKer_charTwist_inv (g : G) (v : V) :
    ρ g v - (χ g : k) • v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) :=
  coinvariantsKer_charTwist_inv_le_iff.1 le_rfl g v

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the span of the elements
`ρ g v - χ(g) v`. -/
theorem coinvariantsKer_charTwist_inv_eq_span :
    Coinvariants.ker (charTwist χ⁻¹ ρ) =
      Submodule.span k (Set.range fun p : G × V ↦ ρ p.1 p.2 - (χ p.1 : k) • p.2) :=
  eq_of_forall_ge_iff fun B ↦ by
    simp [coinvariantsKer_charTwist_inv_le_iff, Submodule.span_le, Set.range_subset_iff]

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the sum of the ranges of the operators
`ρ g - χ(g)`. -/
theorem coinvariantsKer_charTwist_inv_eq_iSup_range :
    Coinvariants.ker (charTwist χ⁻¹ ρ) = ⨆ g, LinearMap.range (ρ g - (χ g : k) • 1) :=
  eq_of_forall_ge_iff fun B ↦ by
    simp [coinvariantsKer_charTwist_inv_le_iff, LinearMap.range_le_iff_comap,
      Submodule.eq_top_iff']

/-- A `G`-stable submodule `B` contains the coinvariant kernel of the twist of `ρ` by `χ⁻¹` if and
only if `G` acts on `V ⧸ B` through `χ`. -/
theorem coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul {B : Submodule k V}
    (hB : ∀ g, B ≤ B.comap (ρ g)) :
    Coinvariants.ker (charTwist χ⁻¹ ρ) ≤ B ↔
      ∀ g, B.mapQ B (ρ g) (hB g) = (χ g : k) • LinearMap.id := by
  rw [coinvariantsKer_charTwist_inv_le_iff]
  refine forall_congr' fun g ↦ ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
    simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] using h v
  · simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] using
      LinearMap.congr_fun h (Submodule.Quotient.mk v)

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the smallest `G`-stable submodule `B`
such that `G` acts on `V ⧸ B` through `χ`. -/
theorem isLeast_coinvariantsKer_charTwist_inv :
    IsLeast {B : Submodule k V | ∃ hB : ∀ g, B ≤ B.comap (ρ g),
      ∀ g, B.mapQ B (ρ g) (hB g) = (χ g : k) • LinearMap.id}
      (Coinvariants.ker (charTwist χ⁻¹ ρ)) :=
  ⟨⟨fun g _ hv ↦ apply_mem_of_charTwist_apply_mem (apply_mem_coinvariantsKer _) g hv,
    (coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul _).1 le_rfl⟩,
    fun _ ⟨hB, h⟩ ↦ (coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul hB).2 h⟩

/-- If `ρ g` multiplies `v` by a scalar `c` such that `c - χ g` is a unit, then `v` lies in the
coinvariant kernel of the twist of `ρ` by `χ⁻¹`. -/
theorem mem_coinvariantsKer_charTwist_inv_of_apply_eq_smul {g : G} {v : V} {c : k}
    (hv : ρ g v = c • v) (hc : IsUnit (c - χ g)) :
    v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) := by
  rw [← Submodule.smul_mem_iff_of_isUnit _ hc, sub_smul, ← hv]
  exact apply_sub_smul_mem_coinvariantsKer_charTwist_inv g v

/-- Over a field, if `ρ g` fixes `v` and `χ g ≠ 1`, then `v` lies in the coinvariant kernel of the
twist of `ρ` by `χ⁻¹`. -/
theorem mem_coinvariantsKer_charTwist_inv_of_apply_eq {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} {χ : G →* kˣ} {g : G} {v : V} (hv : ρ g v = v)
    (hχ : χ g ≠ 1) : v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) :=
  mem_coinvariantsKer_charTwist_inv_of_apply_eq_smul (c := 1) (by rw [hv, one_smul])
    (sub_ne_zero.2 fun h ↦ hχ (Units.val_eq_one.1 h.symm)).isUnit

/-! ### Characters of a normal subgroup -/

section Normal

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) {N : Subgroup G} [N.Normal]

/-- Let `θ` be a character of a normal subgroup `N` and `θ'` its conjugate `n ↦ θ (g n g⁻¹)`. Then
`ρ g` carries the coinvariant kernel of the twist by `θ'⁻¹` of the restriction of `ρ` to `N` onto
that of the twist by `θ⁻¹`. -/
theorem apply_mem_coinvariantsKer_charTwist_inv_iff {θ θ' : N →* kˣ} {g : G}
    (h : ∀ n, θ' n = θ (MulAut.conjNormal g n)) {v : V} :
    ρ g v ∈ Coinvariants.ker (charTwist θ⁻¹ (ρ.comp N.subtype)) ↔
      v ∈ Coinvariants.ker (charTwist θ'⁻¹ (ρ.comp N.subtype)) := by
  have key {θ θ' : N →* kˣ} {g : G} (h : ∀ n, θ' n = θ (MulAut.conjNormal g n)) :
      Coinvariants.ker (charTwist θ'⁻¹ (ρ.comp N.subtype)) ≤
        (Coinvariants.ker (charTwist θ⁻¹ (ρ.comp N.subtype))).comap (ρ g) := by
    refine Submodule.map_le_iff_le_comap.1 <| coinvariantsKer_map_le (k := k) (K := k) _
      (MulAut.conjNormal g) (ρ g) fun n v ↦ ?_
    simp [h, ← mul_apply_eq_comp, ← map_mul]
  refine ⟨fun hv ↦ ?_, fun hv ↦ key h hv⟩
  have := key (θ := θ') (θ' := θ) (g := g⁻¹) (fun n ↦ by rw [h, map_inv, MulAut.apply_inv_self]) hv
  simpa using this

end Normal

end Representation
