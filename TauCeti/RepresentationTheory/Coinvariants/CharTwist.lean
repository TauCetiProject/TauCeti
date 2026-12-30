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
* `Representation.coinvariantsKer_charTwist_inv_eq_iSup_range`: it is the sum of the ranges of the
  operators `ρ g - χ(g)`.
* `Representation.coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul` and
  `Representation.isLeast_coinvariantsKer_charTwist_inv`: its universal property, in terms of the
  action of `G` on the quotients of `V`.
* `Representation.IntertwiningMap.map_coinvariantsKer_charTwist_inv_of_surjective`: a surjective
  intertwining map carries the coinvariant kernel of the twist onto that of the twisted target.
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

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}

/-- An intertwining map `ρ → σ` carries the coinvariant kernel of the twist of `ρ` by `χ⁻¹` into
that of the twist of `σ`. -/
theorem map_coinvariantsKer_charTwist_inv_le (f : IntertwiningMap ρ σ) :
    (Coinvariants.ker (charTwist χ⁻¹ ρ)).map f.toLinearMap ≤
      Coinvariants.ker (charTwist χ⁻¹ σ) := by
  rw [Submodule.map_le_iff_le_comap, coinvariantsKer_charTwist_inv_le_iff]
  intro g v
  simpa [f.isIntertwining] using apply_sub_smul_mem_coinvariantsKer_charTwist_inv g (f v)

/-- A surjective intertwining map `ρ → σ` carries the coinvariant kernel of the twist of `ρ` by
`χ⁻¹` onto that of the twist of `σ`. -/
theorem map_coinvariantsKer_charTwist_inv_of_surjective (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) :
    (Coinvariants.ker (charTwist χ⁻¹ ρ)).map f.toLinearMap =
      Coinvariants.ker (charTwist χ⁻¹ σ) := by
  refine le_antisymm f.map_coinvariantsKer_charTwist_inv_le
    (coinvariantsKer_charTwist_inv_le_iff.2 fun g w ↦ ?_)
  obtain ⟨v, rfl⟩ := hf w
  exact ⟨_, apply_sub_smul_mem_coinvariantsKer_charTwist_inv g v, by simp [f.isIntertwining]⟩

end IntertwiningMap

end Representation
