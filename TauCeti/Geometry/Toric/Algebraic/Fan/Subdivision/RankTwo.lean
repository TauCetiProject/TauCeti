/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

private theorem finrank_span_eq_card_toricRay (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (hσ : IsRegularCone i σ) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Nat.card (ToricRay σ) := by
  have h := hσ.finrank_span_face_eq_card_rays hi ⟨σ, PointedCone.IsFaceOf.refl σ⟩
  rw [hσ.faceOrderIso_apply hi ⟨σ, PointedCone.IsFaceOf.refl σ⟩, ToricRay.range_faceEmbedding] at h
  refine h.trans (Nat.card_congr (Equiv.ofBijective (fun ρ ↦ ρ.val) ⟨fun _ _ h ↦ Subtype.ext h,
    fun ρ ↦ ⟨⟨ρ, fun _ hx ↦ ρ.val.isFaceOf.le hx⟩, rfl⟩⟩))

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
  have hB0 : B 0 = i (b 0) := by simpa using hi.isBaseChange.basis_apply b 0
  have hB1 : B 1 = i (b 1) := by simpa using hi.isBaseChange.basis_apply b 1
  rw [← hB0, ← hB1, Submodule.mem_span_pair]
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
    have hc := hi.realCharacter_coord b j
    have hv := DFunLike.congr_fun hc (i v)
    rw [hi.realCharacter_apply] at hv
    simpa [Module.Basis.coord_apply] using hv.symm
  rw [hrepr 0, hrepr 1]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩⟩

private theorem isPrimitive_iff_coprime_repr (b : Module.Basis (Fin 2) ℤ N) {v : N}
    (hv0 : 0 ≤ b.repr v 0) (hv1 : 0 ≤ b.repr v 1) :
    IsPrimitive v ↔ Nat.Coprime (b.repr v 0).toNat (b.repr v 1).toNat := by
  have hsum : (b.repr v 0).toNat • b 0 + (b.repr v 1).toNat • b 1 = v := by
    have h0 : ((b.repr v 0).toNat : ℤ) = b.repr v 0 := Int.toNat_of_nonneg hv0
    have h1 : ((b.repr v 1).toNat : ℤ) = b.repr v 1 := Int.toNat_of_nonneg hv1
    have hv := b.sum_repr v
    rw [Fin.sum_univ_two] at hv
    calc (b.repr v 0).toNat • b 0 + (b.repr v 1).toNat • b 1
        = ((b.repr v 0).toNat : ℤ) • b 0 + ((b.repr v 1).toNat : ℤ) • b 1 := by
          rw [natCast_zsmul, natCast_zsmul]
      _ = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by rw [h0, h1]
      _ = v := hv
  rw [isPrimitive_def]
  constructor
  · rintro ⟨f, hf⟩
    refine Nat.coprime_of_dvd' fun k _ hk0 hk1 ↦ ?_
    have hdvd : (k : ℤ) ∣ 1 := by
      rw [← hf, ← hsum, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hk0) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hk1) _)
    exact Int.natCast_dvd_natCast.1 (by simpa using hdvd)
  · intro hcop
    have h0abs : ((b.repr v 0).natAbs : ℤ) = b.repr v 0 := by omega
    have h1abs : ((b.repr v 1).natAbs : ℤ) = b.repr v 1 := by omega
    have hcop' : Nat.Coprime (b.repr v 0).natAbs (b.repr v 1).natAbs := by
      rwa [show (b.repr v 0).natAbs = (b.repr v 0).toNat by omega,
        show (b.repr v 1).natAbs = (b.repr v 1).toNat by omega]
    obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_nat_coprime.2 hcop'
    refine ⟨x • b.coord 0 + y • b.coord 1, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    simpa [h0abs, h1abs] using hxy

private theorem eq_of_isFaceOf_of_pos_smul_add_smul_mem {v₀ v₁ : V} {F : PointedCone ℝ V}
    (hF : F.IsFaceOf (PointedCone.hull ℝ {v₀, v₁})) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hmem : a • v₀ + c • v₁ ∈ F) : F = PointedCone.hull ℝ {v₀, v₁} := by
  have hv₀ : v₀ ∈ PointedCone.hull ℝ {v₀, v₁} := PointedCone.subset_hull (by simp)
  have hv₁ : v₁ ∈ PointedCone.hull ℝ {v₀, v₁} := PointedCone.subset_hull (by simp)
  have h0F : v₀ ∈ F := hF.mem_of_smul_add_smul_mem_left hv₀ hv₁ ha hc hmem
  have h1F : v₁ ∈ F := hF.mem_of_smul_add_smul_mem_right hv₀ hv₁ ha hc hmem
  exact hF.le.antisymm (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption))

private theorem Fan.finrank_span_le_two_of_isRegular (hrank : Module.finrank ℤ N = 2)
    (Φ : Fan i) (hΦ : Φ.IsRegular) {σ : PointedCone ℝ V} (hσ : σ ∈ Φ.cones) :
    Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) ≤ 2 := by
  have _ := Φ.lattice.free
  have _ := Φ.lattice.finite
  have hreg := Fan.isRegular_iff.1 hΦ σ hσ
  rw [finrank_span_eq_card_toricRay Φ.lattice hreg]
  exact hreg.card_toricRay_le_finrank.trans hrank.le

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

private theorem ne_bot_of_finrank_eq_two {σ : PointedCone ℝ V}
    (hdim : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2) : σ ≠ ⊥ := fun h0 ↦ by
  rw [h0, show ((⊥ : PointedCone ℝ V) : Set V) = {0} from rfl,
    Submodule.span_singleton_eq_bot.2 rfl, finrank_bot] at hdim
  omega

private theorem eq_bot_of_finrank_span_eq_zero (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hdim : Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 0) :
    σ = ⊥ := by
  have _ := hi.finiteDimensional
  have hspan : Submodule.span ℝ (σ : Set V) = ⊥ := Submodule.finrank_eq_zero.1 hdim
  exact le_antisymm (fun x hx ↦ (Submodule.mem_bot ℝ).1 (hspan ▸ Submodule.subset_span hx)) bot_le

private theorem finrank_span_hull_basis_eq_two (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) (b : Module.Basis (Fin 2) ℤ N) :
    Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ {i (b 0), i (b 1)} : Set V)) = 2 := by
  have _ := hi.finiteDimensional
  have hspan_top : Submodule.span ℝ (PointedCone.hull ℝ {i (b 0), i (b 1)} : Set V) = ⊤ := by
    rw [eq_top_iff, ← (hi.isBaseChange.basis b).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    have hk : hi.isBaseChange.basis b k = i (b k) := by simpa using hi.isBaseChange.basis_apply b k
    rw [hk]
    exact Submodule.subset_span (PointedCone.subset_hull (by fin_cases k <;> simp))
  rw [hspan_top, finrank_top, ← hi.finrank_eq, hrank]

private theorem finrank_span_hull_basis_add (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) (b : Module.Basis (Fin 2) ℤ N) (j : Fin 2) :
    Module.finrank ℝ
      (Submodule.span ℝ (PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} : Set V)) = 2 := by
  have _ := hi.finiteDimensional
  have hj : i (b j) ∈ Submodule.span ℝ
      (PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} : Set V) :=
    Submodule.subset_span (PointedCone.subset_hull (Set.mem_insert _ _))
  have ha : i (b 0 + b 1) ∈ Submodule.span ℝ
      (PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} : Set V) :=
    Submodule.subset_span (PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have htop : Submodule.span ℝ (PointedCone.hull ℝ {i (b j), i (b 0 + b 1)} : Set V) = ⊤ := by
    rw [eq_top_iff, ← (hi.isBaseChange.basis b).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [show hi.isBaseChange.basis b k = i (b k) by simpa using hi.isBaseChange.basis_apply b k]
    fin_cases j <;> fin_cases k
    · exact hj
    · simpa [map_add] using Submodule.sub_mem _ ha hj
    · simpa [map_add] using Submodule.sub_mem _ ha hj
    · exact hj
  rw [htop, finrank_top, ← hi.finrank_eq, hrank]

private theorem Fan.starSubdivisionAlong_cones_rankTwo (hrank : Module.finrank ℤ N = 2)
    {Φ : Fan i} (hΦ : Φ.IsRegular) {τ : PointedCone ℝ V} (hτ : τ ∈ Φ.cones)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2)
    (b : Module.Basis (Fin 2) ℤ N) {e : ToricRay τ ≃ Fin 2}
    (hgen : ∀ ρ, primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ = b (e ρ))
    (hsum : ∑ ρ ∈ ToricRay.faceFinset (PointedCone.IsFaceOf.refl τ) (Φ.isToricCone hτ).fg,
      primitiveGenerator Φ.lattice (Φ.isToricCone hτ) ρ = b 0 + b 1) :
    PointedCone.hull ℝ {i (b 0), i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1), i (b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    PointedCone.hull ℝ {i (b 0 + b 1)} ∈ (Φ.starSubdivisionAlong hΦ hτ).cones ∧
    Module.finrank ℝ (Submodule.span ℝ (PointedCone.hull ℝ {i (b 0), i (b 0 + b 1)} : Set V)) = 2 ∧
    Module.finrank ℝ
      (Submodule.span ℝ (PointedCone.hull ℝ {i (b 0 + b 1), i (b 1)} : Set V)) = 2 := by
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
    have hτ0 : τ ≠ ⊥ := ne_bot_of_finrank_eq_two hdim
    have hcoe := Φ.coe_toCone_starSubdivisionAlongRay hΦ hτ hτ0
    rw [hsum] at hcoe
    rw [← hcoe]
    exact (Φ.starSubdivisionAlongRay hΦ hτ hτ0).toCone.property
  have hdim1 := finrank_span_hull_basis_add Φ.lattice hrank b 1
  rw [Set.pair_comm] at hdim1
  exact ⟨h01, h11, hray, finrank_span_hull_basis_add Φ.lattice hrank b 0, hdim1⟩

private theorem mem_hull_basis_singleton_iff (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (j : Fin 2) (x : V) :
    x ∈ PointedCone.hull ℝ {i (b j)} ↔
      0 ≤ (hi.isBaseChange.basis b).repr x j ∧ (hi.isBaseChange.basis b).repr x (1 - j) = 0 := by
  let B := hi.isBaseChange.basis b
  have hBj : i (b j) = B j := by simpa using (hi.isBaseChange.basis_apply b j).symm
  rw [hBj, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : 0 ≤ (c : ℝ) := c.property
    have hmul : (c • B j) = (c : ℝ) • B j := rfl
    rw [hmul, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply]
    fin_cases j <;> simp [smul_eq_mul, hc]
  · rintro ⟨hj, h1j⟩
    refine ⟨⟨B.repr x j, hj⟩, B.repr.injective ?_⟩
    ext k
    have hmul : ((⟨B.repr x j, hj⟩ : Nonneg ℝ) • B j) = (B.repr x j : ℝ) • B j := rfl
    rw [hmul, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    fin_cases j
    · have : B.repr x 1 = 0 := by simpa using h1j
      fin_cases k <;> simp [this]
    · have : B.repr x 0 = 0 := by simpa using h1j
      fin_cases k <;> simp [this]

private theorem isFaceOf_hull_basis_singleton (hi : IsIntegralLattice i)
    (b : Module.Basis (Fin 2) ℤ N) (j : Fin 2) :
    (PointedCone.hull ℝ {i (b j)}).IsFaceOf (PointedCone.hull ℝ {i (b 0), i (b 1)}) := by
  refine ⟨Submodule.span_mono (by fin_cases j <;> simp), fun {x y a} hx hy ha hmem ↦ ?_⟩
  rw [mem_hull_basis_pair_iff hi b] at hx hy
  rw [mem_hull_basis_singleton_iff hi b j] at hmem ⊢
  have hx1j : 0 ≤ (hi.isBaseChange.basis b).repr x (1 - j) := by fin_cases j <;> simp [hx.1, hx.2]
  have hy1j : 0 ≤ (hi.isBaseChange.basis b).repr y (1 - j) := by fin_cases j <;> simp [hy.1, hy.2]
  have hzero : a * (hi.isBaseChange.basis b).repr x (1 - j) +
      (hi.isBaseChange.basis b).repr y (1 - j) = 0 := by
    simpa [map_add, map_smul] using hmem.2
  have hxeq : (hi.isBaseChange.basis b).repr x (1 - j) = 0 := by nlinarith
  have hxj : 0 ≤ (hi.isBaseChange.basis b).repr x j := by fin_cases j <;> simp [hx.1, hx.2]
  exact ⟨hxj, hxeq⟩

private theorem isBasis_pair_mem_of_hull_eq (hi : IsIntegralLattice i)
    (hrank : Module.finrank ℤ N = 2) {τ : PointedCone ℝ V}
    {b c : Module.Basis (Fin 2) ℤ N} (hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)})
    (hface : ∀ k : Fin 2, (PointedCone.hull ℝ {i (c k)}).IsFaceOf τ) (k : Fin 2) :
    c k = b 0 ∨ c k = b 1 := by
  have hdim : Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2 :=
    hτ_eq ▸ finrank_span_hull_basis_eq_two hi hrank b
  have hic : i (c k) ∈ PointedCone.hull ℝ {i (b 0), i (b 1)} :=
    hτ_eq ▸ (hface k).le (PointedCone.subset_hull (Set.mem_singleton _))
  obtain ⟨hc0, hc1⟩ := (apply_mem_hull_basis_pair_iff hi b (c k)).1 hic
  have hprim : IsPrimitive (c k) := isPrimitive_def.2 ⟨c.coord k, by simp⟩
  have hcop := (isPrimitive_iff_coprime_repr b hc0 hc1).1 hprim
  by_cases h0z : (b.repr (c k) 0).toNat = 0
  · rw [h0z, Nat.coprime_zero_left] at hcop
    right; exact b.repr.injective (by ext j; fin_cases j <;> simp <;> omega)
  · by_cases h1z : (b.repr (c k) 1).toNat = 0
    · rw [h1z, Nat.coprime_zero_right] at hcop
      left; exact b.repr.injective (by ext j; fin_cases j <;> simp <;> omega)
    · exfalso
      have hrepr : (b.repr (c k) 0).toNat • b 0 + (b.repr (c k) 1).toNat • b 1 = c k := by
        have h0 := b.sum_repr (c k)
        rw [Fin.sum_univ_two, ← Int.toNat_of_nonneg hc0, ← Int.toNat_of_nonneg hc1,
          natCast_zsmul, natCast_zsmul] at h0
        exact h0
      have ha : (0 : ℝ) < (b.repr (c k) 0).toNat := by exact_mod_cast Nat.pos_of_ne_zero h0z
      have hb : (0 : ℝ) < (b.repr (c k) 1).toNat := by exact_mod_cast Nat.pos_of_ne_zero h1z
      have hcomb : ((b.repr (c k) 0).toNat : ℝ) • i (b 0) +
          ((b.repr (c k) 1).toNat : ℝ) • i (b 1) = i (c k) := by
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← i.map_nsmul, ← i.map_nsmul,
          ← i.map_add, hrepr]
      have heq := eq_of_isFaceOf_of_pos_smul_add_smul_mem (hτ_eq ▸ hface k) ha hb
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
    hτ_eq ▸ finrank_span_hull_basis_eq_two Φ.lattice hrank b
  obtain ⟨c, _, hgen, hc_eq, hsum⟩ :=
    exists_basis_of_isRegularCone_finrank_two Φ.lattice hrank (Fan.isRegular_iff.1 hΦ τ hτ) hdim
  have ⟨h0c, h1c, hrayc, _, _⟩ :=
    Φ.starSubdivisionAlong_cones_rankTwo hrank hΦ hτ hdim c hgen hsum
  have hface : ∀ k : Fin 2, (PointedCone.hull ℝ {i (c k)}).IsFaceOf τ := fun k ↦
    hc_eq ▸ isFaceOf_hull_basis_singleton Φ.lattice c k
  have hc0 := isBasis_pair_mem_of_hull_eq Φ.lattice hrank hτ_eq hface 0
  have hc1 := isBasis_pair_mem_of_hull_eq Φ.lattice hrank hτ_eq hface 1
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

/-- A two-dimensional star subdivision of a regular fan is regular. -/
theorem Fan.IsStarSubdivisionStep.isRegular {Φ Ψ : Fan i} (h : Fan.IsStarSubdivisionStep Φ Ψ) :
    Φ.IsRegular := by
  obtain ⟨hΨ, σ, hσ, _, rfl⟩ := h
  exact Ψ.isRegular_starSubdivisionAlong hΨ hσ

/-- A two-dimensional star subdivision of a regular fan subdivides that fan. -/
theorem Fan.IsStarSubdivisionStep.isSubdivision {Φ Ψ : Fan i} (h : Fan.IsStarSubdivisionStep Φ Ψ) :
    Φ.IsSubdivision Ψ := by
  obtain ⟨hΨ, σ, hσ, hdim, rfl⟩ := h
  exact Ψ.starSubdivisionAlong_isSubdivision hΨ hσ (ne_bot_of_finrank_eq_two hdim)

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

private def vecShearLeft : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun f := ![f 0 - f 1, f 1]
  invFun g := ![g 0 + g 1, g 1]
  map_add' f g := by
    ext j; fin_cases j
    · simp; ring
    · simp
  map_smul' r f := by
    ext j; fin_cases j
    · simp; ring
    · simp
  left_inv f := by ext j; fin_cases j <;> simp
  right_inv g := by ext j; fin_cases j <;> simp

private def vecShearRight : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun f := ![f 0, f 1 - f 0]
  invFun g := ![g 0, g 0 + g 1]
  map_add' f g := by
    ext j; fin_cases j
    · simp
    · simp; ring
  map_smul' r f := by
    ext j; fin_cases j
    · simp
    · simp; ring
  left_inv f := by ext j; fin_cases j <;> simp
  right_inv g := by ext j; fin_cases j <;> simp

private noncomputable def basisShearLeft (b : Module.Basis (Fin 2) ℤ N) :
    Module.Basis (Fin 2) ℤ N :=
  Module.Basis.ofRepr ((b.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2))).trans
    (vecShearLeft.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).symm))

private noncomputable def basisShearRight (b : Module.Basis (Fin 2) ℤ N) :
    Module.Basis (Fin 2) ℤ N :=
  Module.Basis.ofRepr ((b.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2))).trans
    (vecShearRight.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).symm))

private theorem basisShearLeft_repr (b : Module.Basis (Fin 2) ℤ N) (v : N) :
    (basisShearLeft b).repr v 0 = b.repr v 0 - b.repr v 1 ∧
      (basisShearLeft b).repr v 1 = b.repr v 1 := by
  simp [basisShearLeft, vecShearLeft]

private theorem basisShearLeft_apply (b : Module.Basis (Fin 2) ℤ N) :
    basisShearLeft b 0 = b 0 ∧ basisShearLeft b 1 = b 0 + b 1 := by
  have h0 : (basisShearLeft b).repr (b 0) = (basisShearLeft b).repr (basisShearLeft b 0) := by
    ext j; fin_cases j <;> simp [basisShearLeft_repr]
  have h1 : (basisShearLeft b).repr (b 0 + b 1) =
      (basisShearLeft b).repr (basisShearLeft b 1) := by
    ext j; fin_cases j <;> simp [basisShearLeft_repr, map_add]
  exact ⟨(basisShearLeft b).repr.injective h0 |>.symm,
    (basisShearLeft b).repr.injective h1 |>.symm⟩

private theorem basisShearRight_repr (b : Module.Basis (Fin 2) ℤ N) (v : N) :
    (basisShearRight b).repr v 0 = b.repr v 0 ∧
      (basisShearRight b).repr v 1 = b.repr v 1 - b.repr v 0 := by
  simp [basisShearRight, vecShearRight]

private theorem basisShearRight_apply (b : Module.Basis (Fin 2) ℤ N) :
    basisShearRight b 0 = b 0 + b 1 ∧ basisShearRight b 1 = b 1 := by
  have h0 : (basisShearRight b).repr (b 0 + b 1) =
      (basisShearRight b).repr (basisShearRight b 0) := by
    ext j; fin_cases j <;> simp [basisShearRight_repr, map_add]
  have h1 : (basisShearRight b).repr (b 1) = (basisShearRight b).repr (basisShearRight b 1) := by
    ext j; fin_cases j <;> simp [basisShearRight_repr]
  exact ⟨(basisShearRight b).repr.injective h0 |>.symm,
    (basisShearRight b).repr.injective h1 |>.symm⟩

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
    have hcop := (isPrimitive_iff_coprime_repr b hw0 hw1).1 hw
    set c₀ := (b.repr w 0).toNat; set c₁ := (b.repr w 1).toNat
    have hsum_w : c₀ • b 0 + c₁ • b 1 = w := by
      have hr := b.sum_repr w
      rw [Fin.sum_univ_two, ← Int.toNat_of_nonneg hw0, ← Int.toNat_of_nonneg hw1,
        natCast_zsmul, natCast_zsmul] at hr
      exact hr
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
          ⟨hΦ, τ, hτ, hτ_eq ▸ finrank_span_hull_basis_eq_two Φ.lattice hrank b, rfl⟩
        rcases lt_trichotomy c₀ c₁ with hlt | heq | hgt
        · have hb' := basisShearRight_apply b; have hr' := basisShearRight_repr b w
          obtain ⟨Φ', hΦ', hray'⟩ := ih _ (by omega :
              ((basisShearRight b).repr w 0).toNat + ((basisShearRight b).repr w 1).toNat < n) _
            hstep.isRegular (basisShearRight b) (hb'.1 ▸ hb'.2 ▸ h1c) (by rw [hb'.1, hb'.2])
            ((apply_mem_hull_basis_pair_iff Φ.lattice (basisShearRight b) w).2
              ⟨by omega, by omega⟩) rfl
          exact ⟨Φ', Relation.ReflTransGen.tail hΦ' hstep, hray'⟩
        · have hc_eq : c₀ = 1 := by simpa [heq] using hcop
          exact ⟨_, Relation.ReflTransGen.single hstep,
            (by simpa [hc_eq, ← heq] using hsum_w.symm : w = b 0 + b 1) ▸ hrayc⟩
        · have hb' := basisShearLeft_apply b; have hr' := basisShearLeft_repr b w
          obtain ⟨Φ', hΦ', hray'⟩ := ih _ (by omega :
              ((basisShearLeft b).repr w 0).toNat + ((basisShearLeft b).repr w 1).toNat < n) _
            hstep.isRegular (basisShearLeft b) (hb'.1 ▸ hb'.2 ▸ h0c) (by rw [hb'.1, hb'.2])
            ((apply_mem_hull_basis_pair_iff Φ.lattice (basisShearLeft b) w).2
              ⟨by omega, by omega⟩) rfl
          exact ⟨Φ', Relation.ReflTransGen.tail hΦ' hstep, hray'⟩

/-- Every primitive lattice vector in the support of a rank-two regular fan appears as a ray
after finitely many star subdivisions along two-dimensional cones. -/
theorem Fan.exists_reflTransGen_isStarSubdivisionStep_ray_mem (hrank : Module.finrank ℤ N = 2)
    {Φ : Fan i} (hΦ : Φ.IsRegular) {w : N} (hw : IsPrimitive w) (hmem : i w ∈ Φ.support) :
    ∃ Φ', Relation.ReflTransGen Fan.IsStarSubdivisionStep Φ' Φ ∧
      PointedCone.hull ℝ {i w} ∈ Φ'.cones := by
  obtain ⟨τ, hτ, hwτ⟩ := Φ.mem_support.1 hmem
  have hle2 := Φ.finrank_span_le_two_of_isRegular hrank hΦ hτ
  rcases show Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 0 ∨
      Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (τ : Set V)) = 2 by omega with h0 | h1 | h2
  · exfalso
    rw [eq_bot_of_finrank_span_eq_zero Φ.lattice h0] at hwτ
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

private theorem pos_add_mem_of_basis_pair {Φ₃ Φ₂ : Fan i} (c b : Module.Basis (Fin 2) ℤ N)
    {τ : PointedCone ℝ V} (hτ_eq : τ = PointedCone.hull ℝ {i (b 0), i (b 1)})
    {m n : ℕ} (hne : m ≠ n) (hvm : i ((m + 1 : ℕ) • c 0 + c 1) ∈ τ)
    (hvn : i ((n + 1 : ℕ) • c 0 + c 1) ∈ τ) (j : Fin 2) :
    0 < (Φ₂.lattice.isBaseChange.basis b).repr
      (i ((m + 1 : ℕ) • c 0 + c 1) + i ((n + 1 : ℕ) • c 0 + c 1)) j := by
  let B := Φ₂.lattice.isBaseChange.basis b
  have hdiff : ((m : ℝ) - n) • i (c 0) =
      i ((m + 1 : ℕ) • c 0 + c 1) - i ((n + 1 : ℕ) • c 0 + c 1) := by
    simp only [i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
    module
  have hm_nn : 0 ≤ B.repr (i ((m + 1 : ℕ) • c 0 + c 1)) j := by
    have h := (mem_hull_basis_pair_iff Φ₂.lattice b _).1 (hτ_eq ▸ hvm)
    fin_cases j
    · exact h.1
    · exact h.2
  have hn_nn : 0 ≤ B.repr (i ((n + 1 : ℕ) • c 0 + c 1)) j := by
    have h := (mem_hull_basis_pair_iff Φ₂.lattice b _).1 (hτ_eq ▸ hvn)
    fin_cases j
    · exact h.1
    · exact h.2
  by_contra hle
  rw [not_lt, map_add, Finsupp.add_apply] at hle
  have h0m : B.repr (i ((m + 1 : ℕ) • c 0 + c 1)) j = 0 := by linarith
  have h0n : B.repr (i ((n + 1 : ℕ) • c 0 + c 1)) j = 0 := by linarith
  have h0c0 : B.repr (i (c 0)) j = 0 := by
    have hd := congrArg (fun u ↦ B.repr u j) hdiff
    rw [map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, h0m, h0n, sub_zero] at hd
    exact (mul_eq_zero.1 hd).resolve_left (sub_ne_zero.2 (Nat.cast_injective.ne hne))
  have h0c1 : B.repr (i (c 1)) j = 0 := by
    have h1 : i (c 1) = i ((m + 1 : ℕ) • c 0 + c 1) - ((m : ℝ) + 1) • i (c 0) := by
      simp only [i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
      module
    rw [h1, map_sub, map_smul, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, h0m, h0c0, mul_zero, sub_zero]
  have hzero : B.repr (B j) j = 0 := by
    let C := Φ₃.lattice.isBaseChange.basis c
    have hsr := C.sum_repr (B j)
    rw [Fin.sum_univ_two, show C 0 = i (c 0) by simpa using Φ₃.lattice.isBaseChange.basis_apply c 0,
      show C 1 = i (c 1) by simpa using Φ₃.lattice.isBaseChange.basis_apply c 1] at hsr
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
  have hdiff : ((m : ℝ) - n) • i (c 0) = i (v m) - i (v n) := by
    simp only [v, i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
    module
  have hc0_span : i (c 0) ∈ Submodule.span ℝ ((f m).val : Set V) := by
    have hmn : (m : ℝ) - n ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hne)
    have hs := Submodule.smul_mem _ ((m : ℝ) - n)⁻¹
      (Submodule.sub_mem _ (Submodule.subset_span hvm) (Submodule.subset_span hvn))
    rwa [← hdiff, smul_smul, inv_mul_cancel₀ hmn, one_smul] at hs
  have hc1_span : i (c 1) ∈ Submodule.span ℝ ((f m).val : Set V) := by
    have h1 : i (c 1) = i (v m) - ((m : ℝ) + 1) • i (c 0) := by
      simp only [v, i.map_add, i.map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
      module
    rw [h1]; exact Submodule.sub_mem _ (Submodule.subset_span hvm) (Submodule.smul_mem _ _ hc0_span)
  have htop : Submodule.span ℝ ((f m).val : Set V) = ⊤ := by
    rw [eq_top_iff, ← (Φ₃.lattice.isBaseChange.basis c).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rw [show Φ₃.lattice.isBaseChange.basis c k = i (c k) by
      simpa using Φ₃.lattice.isBaseChange.basis_apply c k]
    fin_cases k <;> assumption
  have hdimτ : Module.finrank ℝ (Submodule.span ℝ ((f m).val : Set V)) = 2 := by
    rw [htop, finrank_top, ← Φ₂.lattice.finrank_eq, hrank]
  obtain ⟨b, _, _, hτ_eq, _⟩ := exists_basis_of_isRegularCone_finrank_two Φ₂.lattice hrank
    (Fan.isRegular_iff.1 hΦ₂ _ (f m).property) hdimτ
  exact ⟨(f m).val, (f m).property, b, hτ_eq, i (v m) + i (v n),
    Submodule.add_mem _ (hv_mem m) (hv_mem n),
    pos_add_mem_of_basis_pair (Φ₃ := Φ₃) (Φ₂ := Φ₂) c b hτ_eq hne hvm hvn 0,
    pos_add_mem_of_basis_pair (Φ₃ := Φ₃) (Φ₂ := Φ₂) c b hτ_eq hne hvm hvn 1⟩

private theorem not_pos_of_mem_hull_ray {Φ₃ : Fan i} {σ : PointedCone ℝ V} (hσ : σ ∈ Φ₃.cones)
    (b : Module.Basis (Fin 2) ℤ N) (k : Fin 2)
    (hray : PointedCone.hull ℝ {i (b k)} ∈ Φ₃.cones) {x y : V} (hxσ : x ∈ σ) (hyσ : y ∈ σ)
    {a c r : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hzeq : a • x + c • y = r • i (b k)) :
    (Φ₃.lattice.isBaseChange.basis b).repr x (1 - k) = 0 := by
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
  exact (mem_hull_basis_singleton_iff Φ₃.lattice b k x).1 hxray |>.2

private theorem cone_le_of_pos_mem_of_ray_subset {Φ₃ : Fan i} {σ : PointedCone ℝ V}
    (hσ : σ ∈ Φ₃.cones) (b : Module.Basis (Fin 2) ℤ N)
    (hrays : ∀ j : Fin 2, PointedCone.hull ℝ {i (b j)} ∈ Φ₃.cones)
    {x : V} (hxσ : x ∈ σ) (hx0 : 0 < (Φ₃.lattice.isBaseChange.basis b).repr x 0)
    (hx1 : 0 < (Φ₃.lattice.isBaseChange.basis b).repr x 1) :
    σ ≤ PointedCone.hull ℝ {i (b 0), i (b 1)} := by
  let B := Φ₃.lattice.isBaseChange.basis b
  have hB0 : i (b 0) = B 0 := by simpa using (Φ₃.lattice.isBaseChange.basis_apply b 0).symm
  have hB1 : i (b 1) = B 1 := by simpa using (Φ₃.lattice.isBaseChange.basis_apply b 1).symm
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
        rw [hB1, map_smul, Module.Basis.repr_self]
        ext k; fin_cases k <;> simp [hz0])
      have hx0eq := not_pos_of_mem_hull_ray hσ b 1 (hrays 1) hxσ hyσ (by linarith) hx0 hposz hz_eq
      change B.repr x 0 = 0 at hx0eq; linarith
  · have hy1 : B.repr y 1 < 0 := by
      rcases hy_lt with h | h
      · nlinarith
      · exact h
    set z := (-B.repr y 1) • x + B.repr x 1 • y
    have hz1 : B.repr z 1 = 0 := by simp [z, map_add, map_smul]; ring
    have hposz : 0 < B.repr z 0 := by simp [z, map_add, map_smul]; linarith
    have hz_eq : z = (B.repr z 0) • i (b 0) := B.repr.injective (by
      rw [hB0, map_smul, Module.Basis.repr_self]
      ext k; fin_cases k <;> simp [hz1])
    have hx1eq := not_pos_of_mem_hull_ray hσ b 0 (hrays 0) hxσ hyσ (by linarith) hx1 hposz hz_eq
    change B.repr x 1 = 0 at hx1eq; linarith

private theorem Fan.isSubdivision_of_support_eq_of_ray_subset (hrank : Module.finrank ℤ N = 2)
    {Φ₃ Φ₂ : Fan i} (hΦ₃ : Φ₃.IsRegular) (hΦ₂ : Φ₂.IsRegular) (hsupp : Φ₃.support = Φ₂.support)
    (hrays : ∀ ρ : Φ₂.Ray, ρ.toCone.val ∈ Φ₃.cones) : Φ₃.IsSubdivision Φ₂ := by
  refine ⟨fun {σ} hσ ↦ ?_, hsupp⟩
  have hle2 := Φ₃.finrank_span_le_two_of_isRegular hrank hΦ₃ hσ
  rcases show Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 0 ∨
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = 2 by omega with h0 | h1 | h2
  · obtain ⟨τ, hτ, _⟩ := Φ₂.mem_support.1 (hsupp ▸ Φ₃.subset_support hσ (zero_mem σ))
    exact ⟨⊥, Φ₂.bot_mem hτ, (eq_bot_of_finrank_span_eq_zero Φ₃.lattice h0).le⟩
  · let ρ : Φ₃.Ray := ⟨⟨σ, hσ⟩, h1⟩
    obtain ⟨τ, hτ, hpgτ⟩ := Φ₂.mem_support.1 (hsupp ▸ Φ₃.subset_support hσ ρ.primitiveGenerator_mem)
    refine ⟨τ, hτ, ?_⟩
    rw [show σ = ρ.toCone.val from rfl, ρ.toCone_eq_hull_primitiveGenerator,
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
