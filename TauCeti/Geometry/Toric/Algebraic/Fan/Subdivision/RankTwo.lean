/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Star subdivisions and common refinements of rank-two regular fans

In dimension two, every regular cone is spanned by an integral basis `(e₀, e₁)` of the lattice.
Star subdividing a two-dimensional regular cone along its interior replaces `{e₀, e₁}` by the two
regular cones `{e₀, e₀ + e₁}` and `{e₀ + e₁, e₁}` meeting along the new ray `e₀ + e₁`.

This file builds the two-dimensional star-subdivision API:

* **Star subdivision steps (`TauCeti.Toric.Fan.IsStarSubdivisionStep`)**: elementary steps
  consisting of star subdivision along a two-dimensional cone of a regular fan, preserving
  regularity and fan support.
* **Single-ray insertion (`TauCeti.Toric.Fan.exists_reflTransGen_isStarSubdivisionStep_ray_mem`)**:
  every primitive lattice vector in the support of a rank-two regular fan appears as a ray after
  finitely many star subdivisions along two-dimensional cones.
* **Common regular refinement
  (`TauCeti.Toric.Fan.exists_reflTransGen_isStarSubdivisionStep_isSubdivision` and
  `TauCeti.Toric.Fan.IsComplete.exists_reflTransGen_isStarSubdivisionStep_isSubdivision`)**:
  any two rank-two regular fans with the same support (in particular any two complete regular fans)
  admit a common regular refinement obtained from the first by finitely many two-dimensional star
  subdivisions.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.4 and 2.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§3.3 and 10.4.
* M. Gross, P. Hacking and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), Lemma 1.6.
-/

public section

open Set

namespace TauCeti.Toric

/-! ### Rank-two regular cones and two-dimensional star subdivisions -/

section RankTwoCones

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem exists_basis_of_isRegularCone_finrank_two (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) {τ : PointedCone ℝ V} (hτ : IsRegularCone i τ)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2) :
    ∃ (b : Module.Basis (Fin 2) ℤ N) (e : ToricRay τ ≃ Fin 2),
      (∀ ρ, primitiveGenerator hi hτ.toIsToricCone ρ = b (e ρ)) ∧
      τ = PointedCone.hull ℝ {i (b 0), i (b 1)} ∧
      ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg,
        primitiveGenerator hi hτ.toIsToricCone ρ = b 0 + b 1 := by
  have _ := hi.finiteDimensional
  obtain ⟨b', r, hb'⟩ := hτ.exists_basis_finrank
  let b : Module.Basis (Fin 2) ℤ N := b'.reindex (finCongr hrank)
  let r' : ToricRay τ ↪ Fin 2 := r.trans (finCongr hrank).toEmbedding
  have hb : IsExtendingBasis i b r' := ⟨fun ρ ↦ by
    simpa [b, r'] using hb'.isPrimitiveGenerator_apply ρ⟩
  have hspan : Submodule.span ℝ (τ : Set V) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, ← hi.finrank_eq, hrank])
  have hsurj : Function.Surjective r' := hb.surjective_of_span_eq_top hi hτ.toIsToricCone hspan
  let e : ToricRay τ ≃ Fin 2 := Equiv.ofBijective r' ⟨r'.injective, hsurj⟩
  have hgen : ∀ ρ, primitiveGenerator hi hτ.toIsToricCone ρ = b (e ρ) := fun ρ ↦
    ((hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi hτ.toIsToricCone).symm
  have hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)} := by
    rw [← hτ.toIsToricCone.hull_primitiveGenerator hi]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ρ, rfl⟩; rw [hgen ρ]; generalize hk : e ρ = k; fin_cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨e.symm 0, by simp [hgen]⟩
      · exact ⟨e.symm 1, by simp [hgen]⟩
  have hsum : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg,
      primitiveGenerator hi hτ.toIsToricCone ρ = b 0 + b 1 := by
    have hbij : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg,
        primitiveGenerator hi hτ.toIsToricCone ρ = ∑ k : Fin 2, b k := by
      refine Finset.sum_bij (fun ρ _ ↦ e ρ) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e.injective h) (fun k _ ↦ ⟨e.symm k, (ToricRay.mem_faceFinset _ _).2
          (fun _ hx ↦ (e.symm k).val.isFaceOf.le hx), by simp⟩) (fun ρ _ ↦ hgen ρ)
    rw [hbij, Fin.sum_univ_two]
  exact ⟨b, e, hgen, hτ_eq, hsum⟩

private theorem mem_hull_basis_pair_iff (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (x : V) :
    x ∈ PointedCone.hull ℝ {i (b 0), i (b 1)} ↔
      0 ≤ (hi.isBaseChange.basis b).repr x 0 ∧ 0 ≤ (hi.isBaseChange.basis b).repr x 1 := by
  let B := hi.isBaseChange.basis b
  have hB (j : Fin 2) : B j = i (b j) := by
    simp only [B, IsBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap]
  rw [← hB 0, ← hB 1, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₀, c₁, rfl⟩
    simp [B, ← Nonneg.coe_smul, c₀.property, c₁.property]
  · rintro ⟨h0, h1⟩
    refine ⟨⟨B.repr x 0, h0⟩, ⟨B.repr x 1, h1⟩, ?_⟩
    have hx := B.sum_repr x
    rw [Fin.sum_univ_two] at hx
    simpa [Nonneg.mk_smul] using hx

private theorem apply_mem_hull_basis_pair_iff (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (v : N) :
    i v ∈ PointedCone.hull ℝ {i (b 0), i (b 1)} ↔ 0 ≤ b.repr v 0 ∧ 0 ≤ b.repr v 1 := by
  rw [mem_hull_basis_pair_iff hi b]
  have hrepr : ∀ j : Fin 2,
      (hi.isBaseChange.basis b).repr (i v) j = (b.repr v j : ℝ) := fun j ↦ by
    simpa using hi.isBaseChange.basis_repr_comp_apply b v j
  rw [hrepr 0, hrepr 1]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩⟩

private theorem coprime_toNat_repr_of_isPrimitive (b : Module.Basis (Fin 2) ℤ N) {v : N}
    (hv0 : 0 ≤ b.repr v 0) (hv1 : 0 ≤ b.repr v 1) (hv : IsPrimitive v) :
    Nat.Coprime (b.repr v 0).toNat (b.repr v 1).toNat := by
  have h := Int.isCoprime_iff_nat_coprime.1 (b.isPrimitive_iff_isCoprime_repr.1 hv)
  have h0 : (-(b.repr v 0)).toNat = 0 := Int.toNat_eq_zero.2 (neg_nonpos.2 hv0)
  have h1 : (-(b.repr v 1)).toNat = 0 := Int.toNat_eq_zero.2 (neg_nonpos.2 hv1)
  simpa only [← Int.toNat_add_toNat_neg_eq_natAbs, h0, h1, add_zero] using h

private theorem finrank_span_eq_zero_or_one_or_two (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) (σ : PointedCone ℝ V) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 0 ∨
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2 := by
  have _ := hi.finiteDimensional
  have hle := (Submodule.span ℝ (σ : Set V)).finrank_le
  rw [← hi.finrank_eq, hrank] at hle
  omega

private theorem starSubdivisionCone_finrank_two {τ : PointedCone ℝ V} (hτ : IsRegularCone i τ)
    (hi : IsIntegralLattice i) (b : Module.Basis (Fin 2) ℤ N)
    (hsum : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg,
      primitiveGenerator hi hτ.toIsToricCone ρ = b 0 + b 1)
    {e : ToricRay τ ≃ Fin 2} (hgen : ∀ ρ, primitiveGenerator hi hτ.toIsToricCone ρ = b (e ρ))
    (j : Fin 2) :
    starSubdivisionCone hi (ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg)
        hτ.toIsToricCone {some (e.symm j), none} =
      PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} := by
  have hnone : starSubdivisionGenerator hi
      (ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg) hτ.toIsToricCone none =
      b 0 + b 1 := by
    rw [starSubdivisionGenerator_none, hsum]
  have hsome : starSubdivisionGenerator hi
      (ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) hτ.fg) hτ.toIsToricCone
      (some (e.symm j)) = b j := by
    rw [starSubdivisionGenerator_some, hgen, Equiv.apply_symm_apply]
  rw [starSubdivisionCone_def]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, hsome, hnone]
  aesop

private theorem finrank_eq_two_of_basis_mem (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (S : Submodule ℝ V) (h0 : i (b 0) ∈ S) (h1 : i (b 1) ∈ S) :
    Module.finrank ℝ S = 2 := by
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← (hi.isBaseChange.basis b).span_eq, Fin.range_fin_two]
    refine Submodule.span_le.2 ?_
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      IsBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap] using And.intro h0 h1
  rw [htop, finrank_top]
  simpa using Module.finrank_eq_card_basis (hi.isBaseChange.basis b)

private theorem finrank_span_hull_basis_eq_two (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) :
    Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ {i (b 0), i (b 1)} : Set V)) = 2 :=
  finrank_eq_two_of_basis_mem hi b _ (Submodule.subset_span (PointedCone.subset_hull (by simp)))
    (Submodule.subset_span (PointedCone.subset_hull (by simp)))

private theorem Fan.starSubdivisionAlong_cones_rankTwo
    {Φ : Fan i} (hΦ : Φ.IsRegular) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2)
    (b : Module.Basis (Fin 2) ℤ N) {e : ToricRay τ ≃ Fin 2}
    (hgen : ∀ ρ, primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ = b (e ρ))
    (hsum : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) (Φ.isToricCone hτ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ = b 0 + b 1) :
    PointedCone.hull ℝ {i (b 0), i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1), i (b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones := by
  have hτ_reg := Fan.isRegular_iff.1 hΦ τ hτ
  have hmem (j : Fin 2) :
      PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones := by
    rw [← starSubdivisionCone_finrank_two hτ_reg Φ.lattice b hsum hgen j,
      Fan.mem_starSubdivisionAlong_cones]
    refine Or.inr ⟨τ, hτ, le_rfl, (Fan.mem_starSubdivision_cones _ _ _).2
      ⟨{some (e.symm j), none}, ?_, rfl⟩⟩
    refine ⟨e.symm (1 - j), (ToricRay.mem_faceFinset _ _).2 (fun _ hx ↦
      (e.symm (1 - j)).val.isFaceOf.le hx), ?_⟩
    fin_cases j <;> simp [e.symm.injective.eq_iff]
  have h01 := hmem 0
  have h11 :
      PointedCone.hull ℝ {i (b 0 + b 1), i (b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones := by
    simpa only [Set.pair_comm] using hmem 1
  have hray : PointedCone.hull ℝ {i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones := by
    have _ := Φ.lattice.finiteDimensional
    have hτ0 : τ ≠ ⊥ := fun h ↦
      (by decide : (2 : ℕ) ≠ 0) (hdim.symm.trans (PointedCone.finrank_span_coe_eq_zero_iff.2 h))
    have hcoe := Φ.coe_toCone_starSubdivisionAlongRay hΦ hτ hτ0
    rw [hsum] at hcoe
    rw [← hcoe]
    exact (Φ.starSubdivisionAlongRay hΦ hτ hτ0).toCone.property
  exact ⟨h01, h11, hray⟩

private theorem isFaceOf_hull_basis_singleton (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (j : Fin 2) :
    (PointedCone.hull ℝ {i (b j)}).IsFaceOf (PointedCone.hull ℝ {i (b 0), i (b 1)}) := by
  have h := PointedCone.isFaceOf_hull_image (hi.linearIndependent_basis b) rfl {j}
  simpa only [Set.image_singleton, Fin.range_fin_two] using h

private theorem isBasis_pair_mem_of_hull_eq (hi : IsIntegralLattice i)
    {τ : PointedCone ℝ V} {b c : Module.Basis (Fin 2) ℤ N}
    (hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)})
    (hface : ∀ k : Fin 2, (PointedCone.hull ℝ {i (c k)}).IsFaceOf τ) (k : Fin 2) :
    c k = b 0 ∨ c k = b 1 := by
  have hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2 :=
    hτ_eq ▸ finrank_span_hull_basis_eq_two hi b
  have hic : i (c k) ∈ PointedCone.hull ℝ {i (b 0), i (b 1)} :=
    hτ_eq ▸ (hface k).le (PointedCone.subset_hull (Set.mem_singleton _))
  obtain ⟨hc0, hc1⟩ := (apply_mem_hull_basis_pair_iff hi b (c k)).1 hic
  have hprim := c.isPrimitive k
  have hcop := coprime_toNat_repr_of_isPrimitive b hc0 hc1 hprim
  by_cases h0z : (b.repr (c k) 0).toNat = 0
  · rw [h0z, Nat.coprime_zero_left] at hcop
    right; exact b.repr.injective (by ext j; fin_cases j <;> simp <;> omega)
  · by_cases h1z : (b.repr (c k) 1).toNat = 0
    · rw [h1z, Nat.coprime_zero_right] at hcop
      left; exact b.repr.injective (by ext j; fin_cases j <;> simp <;> omega)
    · exfalso
      have ha : (0 : ℝ) < (b.repr (c k) 0 : ℤ) := by exact_mod_cast (by omega : 0 < b.repr (c k) 0)
      have hb : (0 : ℝ) < (b.repr (c k) 1 : ℤ) := by exact_mod_cast (by omega : 0 < b.repr (c k) 1)
      have hcomb : (b.repr (c k) 0 : ℝ) • i (b 0) +
          (b.repr (c k) 1 : ℝ) • i (b 1) = i (c k) := by
        have h := congrArg i (b.sum_repr (c k))
        simpa only [Fin.sum_univ_two, i.map_add, i.map_zsmul, Int.cast_smul_eq_zsmul] using h
      have heq := (hτ_eq ▸ hface k).eq_hull_pair_of_pos_smul_add_smul_mem ha hb
        (hcomb.symm ▸ PointedCone.subset_hull (Set.mem_singleton _))
      have hd1 : Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ {i (c k)} : Set V)) = 1 :=
        PointedCone.finrank_span_coe_hull_singleton fun h0 ↦
          hprim.ne_zero (hi.injective (h0.trans i.map_zero.symm))
      rw [heq, ← hτ_eq, hdim] at hd1; omega

private theorem Fan.starSubdivisionAlong_hull_basis_pair (hrank : Module.finrank ℤ N = 2)
    {Φ : Fan i} (hΦ : Φ.IsRegular) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    (b : Module.Basis (Fin 2) ℤ N) (hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)}) :
    PointedCone.hull ℝ {i (b 0), i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1), i (b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones := by
  have hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2 :=
    hτ_eq ▸ finrank_span_hull_basis_eq_two Φ.lattice b
  obtain ⟨c, _, hgen, hc_eq, hsum⟩ :=
    exists_basis_of_isRegularCone_finrank_two Φ.lattice hrank (Fan.isRegular_iff.1 hΦ τ hτ) hdim
  have ⟨h0c, h1c, hrayc⟩ := Φ.starSubdivisionAlong_cones_rankTwo hΦ hτ hdim c hgen hsum
  have hface : ∀ k : Fin 2, (PointedCone.hull ℝ {i (c k)}).IsFaceOf τ := fun k ↦
    hc_eq ▸ isFaceOf_hull_basis_singleton Φ.lattice c k
  have hc0 := isBasis_pair_mem_of_hull_eq Φ.lattice hτ_eq hface 0
  have hc1 := isBasis_pair_mem_of_hull_eq Φ.lattice hτ_eq hface 1
  have hne : c 0 ≠ c 1 := fun heq ↦ Fin.zero_ne_one (c.injective heq)
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1] at h0c h1c hrayc; exact ⟨h0c, h1c, hrayc⟩
  · rw [h0, h1, add_comm] at h0c h1c hrayc
    exact ⟨by simpa only [Set.pair_comm] using h1c, by simpa only [Set.pair_comm] using h0c, hrayc⟩
  · exact absurd (h0.trans h1.symm) hne

end RankTwoCones

/-! ### Star subdivision steps and single-ray insertion -/

section StarStep

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- `Φ.IsStarSubdivisionStep Ψ` holds when `Φ` is obtained from the regular fan `Ψ` by star
subdivision along a two-dimensional cone of `Ψ`. -/
def Fan.IsStarSubdivisionStep (Φ Ψ : Fan i) : Prop :=
  ∃ (hΨ : Ψ.IsRegular) (σ : PointedCone ℝ V) (hσ : σ ∈ Ψ.cones),
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2 ∧ Φ = Ψ.starSubdivisionAlong hΨ hσ

/-- Star subdivision along a two-dimensional cone of a regular fan is a star subdivision step. -/
theorem Fan.isStarSubdivisionStep_starSubdivisionAlong {Ψ : Fan i} (hΨ : Ψ.IsRegular)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Ψ.cones)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2) :
    (Ψ.starSubdivisionAlong hΨ hσ).IsStarSubdivisionStep Ψ :=
  ⟨hΨ, σ, hσ, hdim, rfl⟩

/-- A two-dimensional star subdivision of a regular fan is regular. -/
theorem Fan.IsStarSubdivisionStep.isRegular {Φ Ψ : Fan i} (h : Fan.IsStarSubdivisionStep Φ Ψ) :
    Φ.IsRegular := by
  obtain ⟨hΨ, σ, hσ, _, rfl⟩ := h
  exact Ψ.isRegular_starSubdivisionAlong hΨ hσ

/-- A two-dimensional star subdivision of a regular fan subdivides that fan. -/
theorem Fan.IsStarSubdivisionStep.isSubdivision {Φ Ψ : Fan i} (h : Fan.IsStarSubdivisionStep Φ Ψ) :
    Φ.IsSubdivision Ψ := by
  obtain ⟨hΨ, σ, hσ, hdim, rfl⟩ := h
  have _ := Ψ.lattice.finiteDimensional
  exact Ψ.starSubdivisionAlong_isSubdivision hΨ hσ fun hbot ↦
    (by decide : (2 : ℕ) ≠ 0) (hdim.symm.trans (PointedCone.finrank_span_coe_eq_zero_iff.2 hbot))

/-- A two-dimensional star subdivision preserves the support of the fan. -/
theorem Fan.IsStarSubdivisionStep.support_eq {Φ Ψ : Fan i} (h : Fan.IsStarSubdivisionStep Φ Ψ) :
    Φ.support = Ψ.support :=
  h.isSubdivision.support_eq

/-- Iterated two-dimensional star subdivisions of a regular fan remain regular. -/
theorem Fan.isRegular_of_reflTransGen_isStarSubdivisionStep {Φ Ψ : Fan i}
    (h : Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ Ψ) (hΨ : Ψ.IsRegular) : Φ.IsRegular := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hΨ
  | head hstep _ _ => exact hstep.isRegular

/-- Iterated two-dimensional star subdivisions subdivide the initial fan. -/
theorem Fan.isSubdivision_of_reflTransGen_isStarSubdivisionStep {Φ Ψ : Fan i}
    (h : Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ Ψ) : Φ.IsSubdivision Ψ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Fan.IsSubdivision.refl _
  | head hstep _ ih => exact hstep.isSubdivision.trans ih

/-- Iterated two-dimensional star subdivisions preserve the support of the fan. -/
theorem Fan.support_eq_of_reflTransGen_isStarSubdivisionStep {Φ Ψ : Fan i}
    (h : Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ Ψ) : Φ.support = Ψ.support :=
  (Fan.isSubdivision_of_reflTransGen_isStarSubdivisionStep h).support_eq

private theorem exists_reflTransGen_ray_mem_of_mem_finrank_two (hrank : Module.finrank ℤ N = 2)
    {w : N} (hw : IsPrimitive w) : ∀ n : ℕ, ∀ (Φ : Fan i) (_ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) {τ : PointedCone ℝ V} (_ : τ ∈ Φ.cones)
    (_ : τ = PointedCone.hull ℝ {i (b 0), i (b 1)}) (_ : i w ∈ τ)
    (_ : (b.repr w 0).toNat + (b.repr w 1).toNat = n),
    ∃ Φ', Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ' Φ ∧
      PointedCone.hull ℝ {i w} ∈ Φ'.cones := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Φ hΦ b τ hτ hτ_eq hmem hn
    obtain ⟨hw0, hw1⟩ := (apply_mem_hull_basis_pair_iff Φ.lattice b w).1 (hτ_eq ▸ hmem)
    have hcop := coprime_toNat_repr_of_isPrimitive b hw0 hw1 hw
    set c₀ := (b.repr w 0).toNat; set c₁ := (b.repr w 1).toNat
    have hsum_w : c₀ • b 0 + c₁ • b 1 = w := by
      simpa only [c₀, c₁, ← natCast_zsmul, Int.toNat_of_nonneg hw0, Int.toNat_of_nonneg hw1,
        Fin.sum_univ_two] using b.sum_repr w
    by_cases hc0 : c₀ = 0
    · rw [hc0, Nat.coprime_zero_left] at hcop
      exact ⟨Φ, Relation.ReflTransGen.refl, (by simpa [hc0, hcop] using hsum_w.symm : w = b 1) ▸
        Φ.mem_of_isFaceOf hτ (hτ_eq ▸ isFaceOf_hull_basis_singleton Φ.lattice b 1)⟩
    · by_cases hc1 : c₁ = 0
      · rw [hc1, Nat.coprime_zero_right] at hcop
        exact ⟨Φ, Relation.ReflTransGen.refl, (by simpa [hc1, hcop] using hsum_w.symm : w = b 0) ▸
          Φ.mem_of_isFaceOf hτ (hτ_eq ▸ isFaceOf_hull_basis_singleton Φ.lattice b 0)⟩
      · obtain ⟨h0c, h1c, hrayc⟩ := Φ.starSubdivisionAlong_hull_basis_pair hrank hΦ hτ b hτ_eq
        have hstep : Fan.IsStarSubdivisionStep (Φ.starSubdivisionAlong hΦ hτ) Φ :=
          Fan.isStarSubdivisionStep_starSubdivisionAlong hΦ hτ
            (hτ_eq ▸ finrank_span_hull_basis_eq_two Φ.lattice b)
        rcases lt_trichotomy c₀ c₁ with hlt | heq | hgt
        · let b' := b.map (LinearEquiv.transvection (f := b.coord 0) (v := b 1) (by simp))
          have hb' : b' 0 = b 0 + b 1 ∧ b' 1 = b 1 := by
            simp [b', Module.Basis.map_apply, LinearMap.transvection.apply]
          have hr' : b'.repr w 0 = b.repr w 0 ∧ b'.repr w 1 = b.repr w 1 - b.repr w 0 := by
            simp [b', Module.Basis.map_repr, LinearEquiv.transvection.symm_eq,
              LinearMap.transvection.apply, Module.Basis.coord_apply, sub_eq_add_neg]
          obtain ⟨Φ', hΦ', hray'⟩ := ih _ (by omega :
              (b'.repr w 0).toNat + (b'.repr w 1).toNat < n) _
            hstep.isRegular b' (hb'.1 ▸ hb'.2 ▸ h1c) (by rw [hb'.1, hb'.2])
            ((apply_mem_hull_basis_pair_iff Φ.lattice b' w).2
              ⟨by omega, by omega⟩) rfl
          exact ⟨Φ', Relation.ReflTransGen.tail hΦ' hstep, hray'⟩
        · have hc_eq : c₀ = 1 := by simpa [heq] using hcop
          exact ⟨_, Relation.ReflTransGen.single hstep,
            (by simpa [hc_eq, ← heq] using hsum_w.symm : w = b 0 + b 1) ▸ hrayc⟩
        · let b' := b.map (LinearEquiv.transvection (f := b.coord 1) (v := b 0) (by simp))
          have hb' : b' 0 = b 0 ∧ b' 1 = b 0 + b 1 := by
            simp [b', Module.Basis.map_apply, LinearMap.transvection.apply, add_comm]
          have hr' : b'.repr w 0 = b.repr w 0 - b.repr w 1 ∧ b'.repr w 1 = b.repr w 1 := by
            simp [b', Module.Basis.map_repr, LinearEquiv.transvection.symm_eq,
              LinearMap.transvection.apply, Module.Basis.coord_apply, sub_eq_add_neg]
          obtain ⟨Φ', hΦ', hray'⟩ := ih _ (by omega :
              (b'.repr w 0).toNat + (b'.repr w 1).toNat < n) _
            hstep.isRegular b' (hb'.1 ▸ hb'.2 ▸ h0c) (by rw [hb'.1, hb'.2])
            ((apply_mem_hull_basis_pair_iff Φ.lattice b' w).2
              ⟨by omega, by omega⟩) rfl
          exact ⟨Φ', Relation.ReflTransGen.tail hΦ' hstep, hray'⟩

/-- Every primitive lattice vector in the support of a rank-two regular fan appears as a ray
after finitely many star subdivisions along two-dimensional cones. -/
theorem Fan.exists_reflTransGen_isStarSubdivisionStep_ray_mem (hrank : Module.finrank ℤ N = 2)
    {Φ : Fan i} (hΦ : Φ.IsRegular) {w : N} (hw : IsPrimitive w) (hmem : i w ∈ Φ.support) :
    ∃ Φ', Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ' Φ ∧
      PointedCone.hull ℝ {i w} ∈ Φ'.cones := by
  obtain ⟨τ, hτ, hwτ⟩ := Φ.mem_support.1 hmem
  have _ := Φ.lattice.finiteDimensional
  rcases finrank_span_eq_zero_or_one_or_two Φ.lattice hrank τ with h0 | h1 | h2
  · exfalso
    rw [PointedCone.finrank_span_coe_eq_zero_iff.1 h0] at hwτ
    exact hw.ne_zero (Φ.lattice.injective
      (((Submodule.mem_bot (Nonneg ℝ)).1 hwτ).trans i.map_zero.symm))
  · let ρ : Φ.Ray := ⟨⟨τ, hτ⟩, h1⟩
    have hpg : ρ.primitiveGenerator = w := ρ.primitiveGenerator_eq_iff.2 ⟨hwτ, hw⟩
    refine ⟨Φ, Relation.ReflTransGen.refl, ?_⟩
    rw [← hpg, ← ρ.toCone_eq_hull_primitiveGenerator]
    exact ρ.toCone.property
  · obtain ⟨b, _, _, hτ_eq, _⟩ := exists_basis_of_isRegularCone_finrank_two Φ.lattice hrank
      (Fan.isRegular_iff.1 hΦ τ hτ) h2
    exact exists_reflTransGen_ray_mem_of_mem_finrank_two hrank hw _ Φ hΦ b hτ hτ_eq hwτ rfl

end StarStep

/-! ### Common regular refinement of rank-two regular fans -/

section CommonRefinement

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem sub_smul_eq_sub_basis_pair (c : Module.Basis (Fin 2) ℤ N) (m n : ℕ) :
    ((m : ℝ) - n) • i (c 0) =
      i ((m + 1 : ℕ) • c 0 + c 1) - i ((n + 1 : ℕ) • c 0 + c 1) := by
  simp only [i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  module

private theorem basis_one_eq_sub_smul (c : Module.Basis (Fin 2) ℤ N) (m : ℕ) :
    i (c 1) = i ((m + 1 : ℕ) • c 0 + c 1) - ((m : ℝ) + 1) • i (c 0) := by
  simp only [i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  module

private theorem pos_add_mem_of_basis_pair (hi : IsIntegralLattice i)
    (c b : Module.Basis (Fin 2) ℤ N)
    {τ : PointedCone ℝ V} (hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)})
    {m n : ℕ} (hne : m ≠ n) (hvm : i ((m + 1 : ℕ) • c 0 + c 1) ∈ τ)
    (hvn : i ((n + 1 : ℕ) • c 0 + c 1) ∈ τ) (j : Fin 2) :
    0 < (hi.isBaseChange.basis b).repr
      (i ((m + 1 : ℕ) • c 0 + c 1) + i ((n + 1 : ℕ) • c 0 + c 1)) j := by
  let B := hi.isBaseChange.basis b
  have hm_nn : 0 ≤ B.repr (i ((m + 1 : ℕ) • c 0 + c 1)) j := by
    have h := (mem_hull_basis_pair_iff hi b _).1 (hτ_eq ▸ hvm)
    fin_cases j
    · exact h.1
    · exact h.2
  have hn_nn : 0 ≤ B.repr (i ((n + 1 : ℕ) • c 0 + c 1)) j := by
    have h := (mem_hull_basis_pair_iff hi b _).1 (hτ_eq ▸ hvn)
    fin_cases j
    · exact h.1
    · exact h.2
  by_contra hle
  rw [not_lt, map_add, Finsupp.add_apply] at hle
  have h0m : B.repr (i ((m + 1 : ℕ) • c 0 + c 1)) j = 0 := by linarith
  have h0n : B.repr (i ((n + 1 : ℕ) • c 0 + c 1)) j = 0 := by linarith
  have h0c0 : B.repr (i (c 0)) j = 0 := by
    have hd := congrArg (fun u ↦ B.repr u j) (sub_smul_eq_sub_basis_pair (i := i) c m n)
    rw [map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, h0m, h0n, sub_zero] at hd
    exact (mul_eq_zero.1 hd).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hne))
  have h0c1 : B.repr (i (c 1)) j = 0 := by
    rw [basis_one_eq_sub_smul c m, map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h0m, h0c0, mul_zero, sub_zero]
  have hzero : B.repr (B j) j = 0 := by
    let C := hi.isBaseChange.basis c
    have hsr := C.sum_repr (B j)
    simp only [Fin.sum_univ_two, C, IsBaseChange.basis_apply,
      AddMonoidHom.coe_toIntLinearMap] at hsr
    have harg := congrArg (fun u ↦ B.repr u j) hsr
    rw [map_add, map_smul, map_smul, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h0c0, h0c1, mul_zero, mul_zero,
      add_zero] at harg
    exact harg.symm
  simp [Module.Basis.repr_self] at hzero

private theorem exists_cone_finrank_two_of_support_eq (hrank : Module.finrank ℤ N = 2)
    {Φ₃ Φ₂ : Fan i} (hΦ₂ : Φ₂.IsRegular) (hsupp : Φ₃.support = Φ₂.support)
    {σ : PointedCone ℝ V} (hσ : σ ∈ Φ₃.cones) (c : Module.Basis (Fin 2) ℤ N)
    (hσ_eq : σ = PointedCone.hull ℝ {i (c 0), i (c 1)}) :
    ∃ τ ∈ Φ₂.cones, ∃ b : Module.Basis (Fin 2) ℤ N, τ = PointedCone.hull ℝ {i (b 0), i (b 1)} ∧
      ∃ x ∈ σ, 0 < (Φ₂.lattice.isBaseChange.basis b).repr x 0 ∧
        0 < (Φ₂.lattice.isBaseChange.basis b).repr x 1 := by
  have _ := Φ₂.lattice.finiteDimensional
  let v (n : ℕ) : N := (n + 1 : ℕ) • c 0 + c 1
  have hv_mem (n : ℕ) : i (v n) ∈ σ := hσ_eq ▸ by
    rw [i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    exact Submodule.add_mem _ (Submodule.smul_mem _ ⟨_, by positivity⟩
      (PointedCone.subset_hull (by simp))) (PointedCone.subset_hull (by simp))
  have hv_supp (n : ℕ) : ∃ τ : Φ₂.cones, i (v n) ∈ τ.val := by
    obtain ⟨τ, hτ, hvin⟩ := Φ₂.mem_support.1 (hsupp ▸ Φ₃.subset_support hσ (hv_mem n))
    exact ⟨⟨τ, hτ⟩, hvin⟩
  choose f hf using hv_supp
  obtain ⟨m, n, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hvm : i (v m) ∈ (f m).val := hf m
  have hvn : i (v n) ∈ (f m).val := hfeq ▸ hf n
  have hc0_span : i (c 0) ∈ Submodule.span ℝ ((f m).val : Set V) := by
    have hmn : (m : ℝ) - n ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hne)
    have hs := Submodule.smul_mem _ ((m : ℝ) - n)⁻¹
      (Submodule.sub_mem _ (Submodule.subset_span hvm) (Submodule.subset_span hvn))
    rwa [← sub_smul_eq_sub_basis_pair c m n, smul_smul, inv_mul_cancel₀ hmn, one_smul] at hs
  have hc1_span : i (c 1) ∈ Submodule.span ℝ ((f m).val : Set V) := by
    rw [basis_one_eq_sub_smul c m]
    exact Submodule.sub_mem _ (Submodule.subset_span hvm) (Submodule.smul_mem _ _ hc0_span)
  have hdimτ := finrank_eq_two_of_basis_mem Φ₂.lattice c _ hc0_span hc1_span
  obtain ⟨b, _, _, hτ_eq, _⟩ := exists_basis_of_isRegularCone_finrank_two Φ₂.lattice hrank
    (Fan.isRegular_iff.1 hΦ₂ _ (f m).property) hdimτ
  exact ⟨(f m).val, (f m).property, b, hτ_eq, i (v m) + i (v n),
    Submodule.add_mem _ (hv_mem m) (hv_mem n),
    pos_add_mem_of_basis_pair Φ₂.lattice c b hτ_eq hne hvm hvn 0,
    pos_add_mem_of_basis_pair Φ₂.lattice c b hτ_eq hne hvm hvn 1⟩

private theorem repr_eq_zero_of_pos_combination_eq_smul_basis {Φ₃ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ₃.cones) (b : Module.Basis (Fin 2) ℤ N) {j k : Fin 2} (hjk : j ≠ k)
    (hray : PointedCone.hull ℝ {i (b k)} ∈ Φ₃.cones) {x y : V} (hxσ : x ∈ σ) (hyσ : y ∈ σ)
    {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hzeq : a • x + c • y = r • i (b k)) :
    (Φ₃.lattice.isBaseChange.basis b).repr x j = 0 := by
  have hzσ : a • x + c • y ∈ σ :=
    Submodule.add_mem _ (Submodule.smul_mem _ ⟨a, ha.le⟩ hxσ) (Submodule.smul_mem _ ⟨c, hc.le⟩ hyσ)
  have hle : PointedCone.hull ℝ {i (b k)} ≤ σ := by
    rw [Submodule.span_singleton_le_iff_mem]
    have hsmul := Submodule.smul_mem _ ⟨r⁻¹, inv_nonneg.2 hr.le⟩ hzσ
    simpa [hzeq, smul_smul, inv_mul_cancel₀ hr.ne'] using hsmul
  have hmem_ray : a • x + c • y ∈ PointedCone.hull ℝ {i (b k)} := by
    rw [hzeq]
    exact Submodule.smul_mem (PointedCone.hull ℝ {i (b k)}) ⟨r, hr.le⟩
      (PointedCone.subset_hull (Set.mem_singleton _))
  have hxray := (Φ₃.isFaceOf_of_le hσ hray hle).mem_of_smul_add_smul_mem_left hxσ hyσ ha hc hmem_ray
  let B := Φ₃.lattice.isBaseChange.basis b
  have hBk : B k = i (b k) := by
    simp only [B, IsBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap]
  rw [← hBk, Submodule.mem_span_singleton] at hxray
  obtain ⟨d, rfl⟩ := hxray
  rw [← Nonneg.coe_smul, map_smul, Module.Basis.repr_self]
  simp [hjk]

private theorem cone_le_of_pos_mem_of_ray_subset {Φ₃ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ₃.cones) (b : Module.Basis (Fin 2) ℤ N)
    (hrays : ∀ j : Fin 2, PointedCone.hull ℝ {i (b j)} ∈ Φ₃.cones)
    {x : V} (hxσ : x ∈ σ) (hx0 : 0 < (Φ₃.lattice.isBaseChange.basis b).repr x 0)
    (hx1 : 0 < (Φ₃.lattice.isBaseChange.basis b).repr x 1) :
    σ ≤ PointedCone.hull ℝ {i (b 0), i (b 1)} := by
  let B := Φ₃.lattice.isBaseChange.basis b
  have hB (j : Fin 2) : B j = i (b j) := by
    simp only [B, IsBaseChange.basis_apply, AddMonoidHom.coe_toIntLinearMap]
  intro y hyσ
  by_contra hnot
  have hy_lt : B.repr y 0 < 0 ∨ B.repr y 1 < 0 := by
    rw [mem_hull_basis_pair_iff Φ₃.lattice b] at hnot
    exact (not_and_or.1 hnot).imp lt_of_not_ge lt_of_not_ge
  by_cases hcmp : B.repr x 1 * B.repr y 0 ≤ B.repr x 0 * B.repr y 1
  · have hy0 : B.repr y 0 < 0 := by
      rcases hy_lt with h | h
      · exact h
      · nlinarith
    set z := (-B.repr y 0) • x + B.repr x 0 • y
    have hz0 : B.repr z 0 = 0 := by simp [z, map_add, map_smul]; ring
    have hz1 : 0 ≤ B.repr z 1 := by simp [z, map_add, map_smul]; linarith
    rcases eq_or_lt_of_le hz1 with h0z | hposz
    · have hz_bot : z = 0 := B.repr.injective (by ext k; fin_cases k <;> simp [hz0, h0z.symm])
      have hxbot := (Φ₃.isFaceOf_of_le hσ (Φ₃.bot_mem hσ) bot_le).mem_of_smul_add_smul_mem_left
        hxσ hyσ (by linarith) hx0 (hz_bot ▸ zero_mem _)
      have hx_eq0 : x = 0 := (Submodule.mem_bot (Nonneg ℝ)).1 hxbot
      rw [hx_eq0, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply] at hx0; linarith
    · have hz_eq : z = (B.repr z 1) • i (b 1) := B.repr.injective (by
        rw [← hB 1, map_smul, Module.Basis.repr_self]
        ext k; fin_cases k <;> simp [hz0])
      have hx0eq : B.repr x 0 = 0 :=
        repr_eq_zero_of_pos_combination_eq_smul_basis hσ b Fin.zero_ne_one (hrays 1)
          hxσ hyσ (by linarith) hx0 hposz hz_eq
      exact (ne_of_gt hx0) hx0eq
  · have hy1 : B.repr y 1 < 0 := by
      rcases hy_lt with h | h
      · nlinarith
      · exact h
    set z := (-B.repr y 1) • x + B.repr x 1 • y
    have hz1 : B.repr z 1 = 0 := by simp [z, map_add, map_smul]; ring
    have hposz : 0 < B.repr z 0 := by simp [z, map_add, map_smul]; linarith
    have hz_eq : z = (B.repr z 0) • i (b 0) := B.repr.injective (by
      rw [← hB 0, map_smul, Module.Basis.repr_self]
      ext k; fin_cases k <;> simp [hz1])
    have hx1eq : B.repr x 1 = 0 :=
      repr_eq_zero_of_pos_combination_eq_smul_basis hσ b Fin.zero_ne_one.symm (hrays 0)
        hxσ hyσ (by linarith) hx1 hposz hz_eq
    exact (ne_of_gt hx1) hx1eq

private theorem Fan.isSubdivision_of_support_eq_of_ray_subset (hrank : Module.finrank ℤ N = 2)
    {Φ₃ Φ₂ : Fan i} (hΦ₃ : Φ₃.IsRegular) (hΦ₂ : Φ₂.IsRegular) (hsupp : Φ₃.support = Φ₂.support)
    (hrays : ∀ ρ : Φ₂.Ray, ρ.toCone.val ∈ Φ₃.cones) : Φ₃.IsSubdivision Φ₂ := by
  refine ⟨fun {σ} hσ ↦ ?_, hsupp⟩
  have _ := Φ₃.lattice.finiteDimensional
  rcases finrank_span_eq_zero_or_one_or_two Φ₃.lattice hrank σ with h0 | h1 | h2
  · obtain ⟨τ, hτ, _⟩ := Φ₂.mem_support.1 (hsupp ▸ Φ₃.subset_support hσ (zero_mem σ))
    exact ⟨⊥, Φ₂.bot_mem hτ, (PointedCone.finrank_span_coe_eq_zero_iff.1 h0).le⟩
  · let ρ : Φ₃.Ray := ⟨⟨σ, hσ⟩, h1⟩
    obtain ⟨τ, hτ, hpgτ⟩ := Φ₂.mem_support.1 (hsupp ▸ Φ₃.subset_support hσ ρ.primitiveGenerator_mem)
    refine ⟨τ, hτ, ?_⟩
    -- The ray was constructed from the cone σ.
    have hρ : ρ.toCone.val = σ := rfl
    rw [← hρ, ρ.toCone_eq_hull_primitiveGenerator,
      Submodule.span_singleton_le_iff_mem]
    exact hpgτ
  · obtain ⟨c, _, _, hσ_eq, _⟩ :=
      exists_basis_of_isRegularCone_finrank_two Φ₃.lattice hrank (Fan.isRegular_iff.1 hΦ₃ σ hσ) h2
    obtain ⟨τ, hτ, b, hτ_eq, x, hxσ, hx0, hx1⟩ :=
      exists_cone_finrank_two_of_support_eq hrank hΦ₂ hsupp hσ c hσ_eq
    have hrays_b : ∀ j : Fin 2, PointedCone.hull ℝ {i (b j)} ∈ Φ₃.cones := fun j ↦ by
      have hd : Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ {i (b j)} : Set V)) = 1 :=
        PointedCone.finrank_span_coe_hull_singleton fun hz ↦
          b.ne_zero j (Φ₂.lattice.injective (hz.trans i.map_zero.symm))
      have hface_j := hτ_eq ▸ isFaceOf_hull_basis_singleton Φ₂.lattice b j
      exact hrays ⟨⟨_, Φ₂.mem_of_isFaceOf hτ hface_j⟩, hd⟩
    exact ⟨τ, hτ, hτ_eq ▸ cone_le_of_pos_mem_of_ray_subset hσ b hrays_b hxσ hx0 hx1⟩

/-- Any two rank-two regular fans with equal support admit a common regular refinement obtained
from the first by finitely many two-dimensional star subdivisions. -/
theorem Fan.exists_reflTransGen_isStarSubdivisionStep_isSubdivision
    (hrank : Module.finrank ℤ N = 2) {Φ₁ Φ₂ : Fan i} (hΦ₁ : Φ₁.IsRegular) (hΦ₂ : Φ₂.IsRegular)
    (hsupp : Φ₁.support = Φ₂.support) :
    ∃ Φ₃ : Fan i, Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ₃ Φ₁ ∧ Φ₃.IsSubdivision Φ₂ := by
  have _ := Φ₂.lattice.free
  have _ := Φ₂.lattice.finite
  let _ : Fintype Φ₂.Ray := Fintype.ofFinite _
  have hind : ∀ s : Finset Φ₂.Ray,
      ∃ Φ' : Fan i, Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ' Φ₁ ∧
        ∀ ρ ∈ s, ρ.toCone.val ∈ Φ'.cones := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Φ₁, Relation.ReflTransGen.refl, fun _ h ↦ by simp at h⟩
    | @insert ρ s _ ih =>
      obtain ⟨Φ', hrt, hmem⟩ := ih
      have hΦ' := Fan.isRegular_of_reflTransGen_isStarSubdivisionStep hrt hΦ₁
      have hsupp_ρ : i ρ.primitiveGenerator ∈ Φ'.support := by
        rw [Fan.support_eq_of_reflTransGen_isStarSubdivisionStep hrt, hsupp]
        exact Φ₂.subset_support ρ.toCone.property ρ.primitiveGenerator_mem
      obtain ⟨Φ'', hrt', hray''⟩ := Fan.exists_reflTransGen_isStarSubdivisionStep_ray_mem
        hrank hΦ' ρ.primitiveGenerator_isPrimitive hsupp_ρ
      refine ⟨Φ'', hrt'.trans hrt, fun ρ' hρ' ↦ ?_⟩
      rcases Finset.mem_insert.1 hρ' with rfl | hρ's
      · rwa [ρ'.toCone_eq_hull_primitiveGenerator]
      · exact (Fan.isSubdivision_of_reflTransGen_isStarSubdivisionStep hrt').ray_mem_cones
          ⟨⟨ρ'.toCone.val, hmem ρ' hρ's⟩, ρ'.property⟩
  obtain ⟨Φ₃, hrt, hrays⟩ := hind Finset.univ
  exact ⟨Φ₃, hrt, Fan.isSubdivision_of_support_eq_of_ray_subset hrank
    (Fan.isRegular_of_reflTransGen_isStarSubdivisionStep hrt hΦ₁) hΦ₂
    ((Fan.support_eq_of_reflTransGen_isStarSubdivisionStep hrt).trans hsupp)
    fun ρ ↦ hrays ρ (Finset.mem_univ ρ)⟩

/-- Any two rank-two complete regular fans admit a common regular refinement obtained from the
first by finitely many two-dimensional star subdivisions. -/
theorem Fan.IsComplete.exists_reflTransGen_isStarSubdivisionStep_isSubdivision
    (hrank : Module.finrank ℤ N = 2) {Φ₁ Φ₂ : Fan i} (hΦ₁ : Φ₁.IsRegular) (hΦ₂ : Φ₂.IsRegular)
    (hc₁ : Φ₁.IsComplete) (hc₂ : Φ₂.IsComplete) :
    ∃ Φ₃ : Fan i, Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ₃ Φ₁ ∧ Φ₃.IsSubdivision Φ₂ := by
  have hsupp : Φ₁.support = Φ₂.support := Set.ext fun x ↦ by
    rw [Φ₁.mem_support, Φ₂.mem_support]
    exact iff_of_true (Φ₁.isComplete_iff.1 hc₁ x) (Φ₂.isComplete_iff.1 hc₂ x)
  exact Fan.exists_reflTransGen_isStarSubdivisionStep_isSubdivision hrank hΦ₁ hΦ₂ hsupp

end CommonRefinement

end TauCeti.Toric
