/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Exact
public import TauCeti.Examples.Algebra.Category.ModuleCat.FiniteProjective.KZero.Relative
import TauCeti.Algebra.Group.Prod

/-!
# The arithmetic Milnor square modulo five

For the ring `D` of pairs of integers congruent modulo five, both projections give
the same rank on projective classes. The free module splits off this rank. The
remaining summand is the image of the Milnor boundary, identified here with
`K₀(ℤ, 5ℤ)` by comparing the kernels of the two boundaries out of `K₁(𝔽₅)`.

`TauCeti.kZero_arithmeticSquare` computes `K₀(D) ≅ ℤ × ℤ/2` and identifies the
torsion generator with the difference of the line patched by 2 and the free line.

## References

* C. A. Weibel, *The K-book*, Chapter III, Theorem 2.6 (Mayer–Vietoris sequence).
-/

public noncomputable section

namespace TauCeti

open Examples.KZeroRelative

local notation "π₅" => Int.castRingHom (ZMod 5)

/-- The ring of pairs of integers congruent modulo five. -/
abbrev arithmeticSquare := RingHom.pullback π₅ π₅

/-- The only units are the two diagonal signs. -/
theorem isUnit_arithmeticSquare_iff (x : arithmeticSquare) :
    IsUnit x ↔ x = 1 ∨ x = -1 := by
  refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
  obtain ⟨⟨a, b⟩, h⟩ := x
  rw [RingHom.isUnit_pullback_mk_iff, Int.isUnit_iff, Int.isUnit_iff]
  have hab : π₅ a = π₅ b := h
  rintro ⟨rfl | rfl, rfl | rfl⟩
  · exact Or.inl rfl
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact Or.inr rfl

local notation "δ₅" => RingHom.milnorBoundary π₅ π₅ (Or.inl ZMod.intCast_surjective)
local notation "p₁" => RingHom.pullbackFst π₅ π₅
local notation "p₂" => RingHom.pullbackSnd π₅ π₅
local notation "𝟙D" =>
  (SplitK0.of (finiteProjectiveModulesRegular arithmeticSquareᵐᵒᵖ) : KZero arithmeticSquare)
local notation "𝟙Z" => (SplitK0.of (finiteProjectiveModulesRegular ℤᵐᵒᵖ) : KZero ℤ)

/-- Both endpoint maps on projective classes agree since reduction is injective on `K₀(ℤ)`. -/
theorem kZeroMap_arithmeticSquare_fst_eq_snd (x : KZero arithmeticSquare) :
    KZero.map p₁ x = KZero.map p₂ x := by
  apply injective_kZeroMap
  rw [KZero.map_map, KZero.map_map, RingHom.pullback_comm_sq]

-- The two legs coincide, so the ratios of their images are just the image of one leg.
private theorem boundary_eq_zero_iff (y : Additive (AlgebraicK1 (ZMod 5))) :
    KZero.Relative.boundary π₅ y = 0 ↔ δ₅ y = 0 := by
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective y
  rw [KZero.Relative.exact_algebraicK1Map_boundary _ _, RingHom.milnorBoundary_ofMul_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x.toMul, 1), by simpa using congrArg Additive.toMul hx⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨Additive.ofMul (a / b), by simp⟩

private theorem exists_boundary_inclusion :
    ∃ i : KZero.Relative π₅ →+ KZero arithmeticSquare, Function.Injective i ∧
      ∀ y, i (KZero.Relative.boundary π₅ y) = δ₅ y := by
  let i := (KZero.Relative.boundary π₅).liftOfSurjective surjective_boundary
    ⟨δ₅, fun y hy ↦ (boundary_eq_zero_iff y).mp hy⟩
  have hi (y) : i (KZero.Relative.boundary π₅ y) = δ₅ y := by simp [i]
  refine ⟨i, (injective_iff_map_eq_zero i).mpr ?_, hi⟩
  intro x hx
  obtain ⟨y, rfl⟩ := surjective_boundary x
  exact (boundary_eq_zero_iff y).mpr ((hi y).symm.trans hx)

/-- The rank and relative coordinates identify the Milnor boundary with the relative
boundary in the second summand. -/
theorem kZero_arithmeticSquare_relative :
    ∃ e : KZero arithmeticSquare ≃+ ℤ × KZero.Relative π₅,
      e 𝟙D = (1, 0) ∧ (∀ y, e (δ₅ y) = (0, KZero.Relative.boundary π₅ y)) ∧
      ∀ x, KZero.map p₁ x = (e x).1 • 𝟙Z := by
  obtain ⟨i, hinj, hi⟩ := exists_boundary_inclusion
  obtain ⟨r, hr⟩ := kZero_int
  let f := (zmultiplesHom _ 𝟙D).coprod i
  have hf (n : ℤ) (y) : f (n, y) = n • 𝟙D + i y := by simp [f]
  have proj (z) : KZero.map p₁ (f z) = z.1 • 𝟙Z := by
    obtain ⟨n, x⟩ := z
    obtain ⟨y, rfl⟩ := surjective_boundary x
    have hz := congrArg Prod.fst (RingHom.prod_map_milnorBoundary
      (π₁ := π₅) (π₂ := π₅) (Or.inl ZMod.intCast_surjective) y)
    rw [hf, hi, map_add, map_zsmul, KZero.map_of_finiteProjectiveModulesRegular]
    simpa using congrArg (n • 𝟙Z + ·) hz
  have hf₀ : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨n, y⟩ h
    have hn := proj (n, y)
    rw [h, map_zero] at hn
    have hn' : n = 0 := by simpa [hr] using congrArg r hn.symm
    subst n
    exact Prod.ext rfl (hinj (by simpa [hf] using h))
  have hf₁ : Function.Surjective f := by
    intro x
    let n := r (KZero.map p₁ x)
    have hx : KZero.map p₁ (x - n • 𝟙D) = 0 := by
      apply r.injective
      simp [n, hr]
    have hm : x - n • 𝟙D ∈ ((KZero.map p₁).prod (KZero.map p₂)).ker := by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.prod_apply,
        ← kZeroMap_arithmeticSquare_fst_eq_snd, hx]
      rfl
    rw [RingHom.ker_prod_map_eq_range_milnorBoundary (Or.inl ZMod.intCast_surjective)] at hm
    obtain ⟨y, hy⟩ := hm
    exact ⟨(n, KZero.Relative.boundary π₅ y), by rw [hf, hi, hy, add_sub_cancel]⟩
  let e := AddEquiv.ofBijective f ⟨hf₀, hf₁⟩
  have he (z) : e z = f z := AddEquiv.ofBijective_apply f _ z
  refine ⟨e.symm, e.symm_apply_eq.mpr ?_, fun y ↦ e.symm_apply_eq.mpr ?_, fun x ↦ ?_⟩
  · simp [he, hf]
  · simp [he, hf, hi]
  · have h := proj (e.symm x)
    rwa [← he, e.apply_symm_apply] at h

/-- The arithmetic square has one free generator and one generator of order two.
The latter is `[M(2)] - [D]`, where `M(2)` patches the two free lines by multiplication
by 2 modulo five. The two endpoint classes are both the first coordinate times `[ℤ]`. -/
theorem kZero_arithmeticSquare :
    ∃ e : KZero arithmeticSquare ≃+ ℤ × ZMod 2,
      e 𝟙D = (1, 0) ∧
      e (SplitK0.of.{0} (RingHom.patchedFiniteProjective π₅ π₅ (Or.inl ZMod.intCast_surjective)
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (ZMod.unitOfCoprime (n := 5) 2 (by norm_num)))) -
          𝟙D) = (0, 1) ∧
      (∀ x, KZero.map p₁ x = (e x).1 • 𝟙Z) ∧
      ∀ x, ((KZero.map p₁).prod (KZero.map p₂)) x = 0 ↔ (e x).1 = 0 := by
  obtain ⟨e, he, hδ, hp⟩ := kZero_arithmeticSquare_relative
  obtain ⟨t, ht⟩ := exists_equiv_zmod_two
  let E := e.trans ((AddEquiv.refl ℤ).prodCongr t)
  have hE (x) : E x = ((e x).1, t (e x).2) := by simp [E, AddEquiv.prodCongr_apply]
  refine ⟨E, by simp [hE, he], ?_, fun x ↦ by rw [hE, hp], ?_⟩
  · have h := hδ (.ofMul (AlgebraicK1.ofUnits (ZMod 5) (ZMod.unitOfCoprime 2 (by norm_num))))
    rw [← boundaryUnit, AlgebraicK1.ofUnits_apply, RingHom.milnorBoundary_mk, one_smul] at h
    simp [hE, h, ht]
  · intro x
    obtain ⟨r, hr⟩ := kZero_int
    rw [AddMonoidHom.prod_apply, ← kZeroMap_arithmeticSquare_fst_eq_snd,
      Prod.mk_eq_zero, and_self, hp, hE, ← r.map_eq_zero_iff]
    simp [hr]

end TauCeti
