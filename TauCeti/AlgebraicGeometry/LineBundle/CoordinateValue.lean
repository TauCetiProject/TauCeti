/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue

/-!
# Values of sections of a line bundle at ring-valued points, in a trivialization

Let `M` be a module sheaf on a scheme `X` with a rank-one trivialization `t` over an open `O`, and
let `x : Spec R ⟶ X` be a point with values in a ring `R`. A section `s` of `M` over an open `U` has
a coordinate in `t`, a regular function on `U ⊓ O`, and that regular function has a value at `x`
(`AlgebraicGeometry.Scheme.Hom.sectionValue`), which is `0` when `x` does not factor through
`U ⊓ O`. This file names that element of `R` as `x.coordinateValue M t s` and records how it depends
on `s` and on `t`: passing to another trivialization `t'` multiplies it by the value of the basis
section of `t` in the trivialization `t'`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.coordinateValue`: the value at `x` of the coordinate of a section.

## Main results

* `AlgebraicGeometry.Scheme.Hom.coordinateValue_add`, `coordinateValue_smul`,
  `coordinateValue_res`: the value is additive and semilinear in the section, and does not change
  under restriction to a smaller open through which `x` factors.
* `AlgebraicGeometry.Scheme.Hom.coordinateValue_trivializationGenerator`: the value of the basis
  section of the trivialization is `1`.
* `AlgebraicGeometry.Scheme.Hom.coordinateValue_eq_mul`: the change of trivialization.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (x : Spec R ⟶ X) (M : X.Modules) {O O' : X.Opens}
  (t : SheafOfModules.free (R := X.ringCatSheaf.over O) PUnit ≅ M.over O)
  (t' : SheafOfModules.free (R := X.ringCatSheaf.over O') PUnit ≅ M.over O') {U : X.Opens}

/-- **The value at a point of a section of a line bundle, in a trivialization.** For a rank-one
trivialization `t` of `M` over `O`, a point `x : Spec R ⟶ X` and a section `s` of `M` over `U`, the
value at `x` of the coordinate of `s` in `t`, a regular function on `U ⊓ O`. It is `0` when `x` does
not factor through `U ⊓ O`. -/
noncomputable def coordinateValue (s : Γ(M, U)) : R :=
  x.sectionValue (trivializationCoordinate M t (homOfLE inf_le_right : U ⊓ O ⟶ O)
    (M.presheaf.map (homOfLE inf_le_left : U ⊓ O ⟶ U).op s))

/-- The defining formula of the value of a section in a trivialization. -/
theorem coordinateValue_def (s : Γ(M, U)) :
    x.coordinateValue M t s =
      x.sectionValue (trivializationCoordinate M t (homOfLE inf_le_right : U ⊓ O ⟶ O)
        (M.presheaf.map (homOfLE inf_le_left : U ⊓ O ⟶ U).op s)) := (rfl)

/-- The value of a section in a trivialization over `O` is computed on any open `W ≤ U ⊓ O` through
which the point factors. -/
theorem coordinateValue_eq_sectionValue {W : X.Opens} (i : W ⟶ U) (j : W ⟶ O) (hW : x ⁻¹ᵁ W = ⊤)
    (s : Γ(M, U)) :
    x.coordinateValue M t s =
      x.sectionValue (trivializationCoordinate M t j (M.presheaf.map i.op s)) := by
  have h : W ≤ U ⊓ O := le_inf i.le j.le
  rw [coordinateValue, ← x.sectionValue_res (homOfLE h) hW, ← trivializationCoordinate_map,
    ← CategoryTheory.comp_apply, ← Functor.map_comp]
  -- Morphisms of opens are unique.
  rfl

/-- The value of a section is `0` at a point that does not factor through its domain. -/
theorem coordinateValue_of_preimage_ne_top (h : x ⁻¹ᵁ U ≠ ⊤) (s : Γ(M, U)) :
    x.coordinateValue M t s = 0 :=
  x.sectionValue_of_preimage_ne_top (fun h' ↦ h (top_le_iff.1
    (h'.ge.trans (x.preimage_mono inf_le_left)))) _

/-- The value of a section is additive. -/
@[simp]
theorem coordinateValue_add (s s' : Γ(M, U)) :
    x.coordinateValue M t (s + s') = x.coordinateValue M t s + x.coordinateValue M t s' := by
  simp only [coordinateValue, map_add, sectionValue_add]

/-- The value of the zero section is `0`. -/
@[simp]
theorem coordinateValue_zero : x.coordinateValue M t (0 : Γ(M, U)) = 0 := by
  simp only [coordinateValue, map_zero, sectionValue_zero]

/-- The value of the negative of a section is the negative of its value. -/
@[simp]
theorem coordinateValue_neg (s : Γ(M, U)) :
    x.coordinateValue M t (-s) = -x.coordinateValue M t s := by
  simp only [coordinateValue, map_neg, sectionValue_neg]

/-- The value of a difference of sections is the difference of the values. -/
@[simp]
theorem coordinateValue_sub (s s' : Γ(M, U)) :
    x.coordinateValue M t (s - s') = x.coordinateValue M t s - x.coordinateValue M t s' := by
  simp only [coordinateValue, map_sub, sectionValue_sub]

/-- The value of a multiple of a section by a regular function is the product of the values. -/
@[simp]
theorem coordinateValue_smul (r : Γ(X, U)) (s : Γ(M, U)) :
    x.coordinateValue M t (r • s) = x.sectionValue r * x.coordinateValue M t s := by
  by_cases h : x ⁻¹ᵁ (U ⊓ O) = ⊤
  · rw [coordinateValue, Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul, sectionValue_mul,
      x.sectionValue_res _ h, coordinateValue]
  · simp only [coordinateValue, x.sectionValue_of_preimage_ne_top h, mul_zero]

/-- The value of a section does not change under restriction to a smaller open through which the
point factors. -/
theorem coordinateValue_res {W : X.Opens} (i : W ⟶ U) (hW : x ⁻¹ᵁ W = ⊤) (s : Γ(M, U)) :
    x.coordinateValue M t (M.presheaf.map i.op s) = x.coordinateValue M t s := by
  by_cases h : x ⁻¹ᵁ O = ⊤
  · have hWO : x ⁻¹ᵁ (W ⊓ O) = ⊤ := by rw [preimage_inf, hW, h, inf_top_eq]
    rw [coordinateValue, x.coordinateValue_eq_sectionValue M t (homOfLE inf_le_left ≫ i)
      (homOfLE inf_le_right) hWO, op_comp, Functor.map_comp, CategoryTheory.comp_apply]
  · have h' (W : X.Opens) : x ⁻¹ᵁ (W ⊓ O) ≠ ⊤ := fun h' ↦ h (top_le_iff.1
      (h'.ge.trans (x.preimage_mono inf_le_right)))
    simp only [coordinateValue, x.sectionValue_of_preimage_ne_top (h' _)]

/-- The value of the basis section of a trivialization is `1`. -/
theorem coordinateValue_trivializationGenerator (h : x ⁻¹ᵁ O = ⊤) :
    x.coordinateValue M t (trivializationGenerator M t) = 1 := by
  rw [x.coordinateValue_eq_sectionValue M t (𝟙 O) (𝟙 O) h,
    trivializationCoordinate_map_trivializationGenerator, x.sectionValue_one h]

/-- **Change of trivialization.** The value of a section in the trivialization `t'` is its value in
the trivialization `t` times the value in `t'` of the basis section of `t`. -/
theorem coordinateValue_eq_mul (h : x ⁻¹ᵁ O = ⊤) (h' : x ⁻¹ᵁ O' = ⊤) (s : Γ(M, U)) :
    x.coordinateValue M t' s =
      x.coordinateValue M t s * x.coordinateValue M t' (trivializationGenerator M t) := by
  by_cases hU : x ⁻¹ᵁ U = ⊤
  · have hW : x ⁻¹ᵁ (U ⊓ O ⊓ O') = ⊤ := by rw [preimage_inf, preimage_inf, hU, h, h']; simp
    let i : U ⊓ O ⊓ O' ⟶ U := homOfLE (inf_le_left.trans inf_le_left)
    let j : U ⊓ O ⊓ O' ⟶ O := homOfLE (inf_le_left.trans inf_le_right)
    let j' : U ⊓ O ⊓ O' ⟶ O' := homOfLE inf_le_right
    rw [x.coordinateValue_eq_sectionValue M t' i j' hW,
      x.coordinateValue_eq_sectionValue M t i j hW,
      x.coordinateValue_eq_sectionValue M t' j j' hW, ← sectionValue_mul, ← smul_eq_mul,
      ← LinearEquiv.map_smul, ← eq_trivializationCoordinate_smul_map_trivializationGenerator]
  · rw [x.coordinateValue_of_preimage_ne_top M t' hU, x.coordinateValue_of_preimage_ne_top M t hU,
      zero_mul]

end AlgebraicGeometry.Scheme.Hom
