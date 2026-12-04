/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex

/-!
# Normalized Hochschild chains of a ring over itself

The normalized Hochschild complex of a commutative ring `k` over itself is `k` in degree zero
and zero in positive degrees, since every tensor `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1` equals
`a₁ (a₀ ⊗ 1 ⊗ a₂ ⊗ ⋯ ⊗ aₙ)`, which is degenerate.
Hence `HH₀(k/k) ≅ k`, `HHₙ(k/k) = 0` for `n ≥ 1`, and `B(1) = 0`. The normalized Hochschild
mixed complex of `k` over itself is isomorphic, hence quasi-isomorphic, to `(k, 0, 0)`: `k` in
degree zero with `b = B = 0`.
-/

public section

open CategoryTheory Limits TauCeti.normalizedHochschildChains

namespace TauCeti.Examples.HochschildSelf

variable (R : Type*) [CommRing R]

/-- In degree zero the normalized Hochschild chains of `R` over itself are `R`. -/
example : normalizedHochschildChains R R 0 ≃ₗ[R] R := zeroEquiv R R

/-- Connes' operator vanishes on `1` in degree zero: `1 ⊗ 1` is degenerate. -/
example : B R R 0 (tensor R R 0 ![1]) = 0 :=
  Subsingleton.elim _ _

/-- The normalized Hochschild complex of `R` over itself is zero in positive degrees. -/
lemma isZero_chainComplex_X_succ (n : ℕ) : IsZero ((chainComplex R R).X (n + 1)) :=
  (ModuleCat.isZero_of_subsingleton (.of R (normalizedHochschildChains R R (n + 1)))).of_iso
    (chainComplexXIso R R (n + 1))

/-- `HHₙ(R/R) = 0` for `n ≥ 1`. -/
theorem isZero_homology_succ (n : ℕ) : IsZero ((chainComplex R R).homology (n + 1)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_chainComplex_X_succ R n)

/-- `HH₀(R/R) ≅ R`. -/
noncomputable def homologyZeroIso : (chainComplex R R).homology 0 ≅ ModuleCat.of R R :=
  ((chainComplex R R).isoHomologyπ 1 0 (by simp)
      ((isZero_chainComplex_X_succ R 0).eq_of_src _ _)).symm ≪≫
    (chainComplex R R).iCyclesIso 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp)) ≪≫
    chainComplexXIso R R 0 ≪≫ (zeroEquiv R R).toModuleIso

/-- `homologyZeroIso` sends the class of a degree-zero cycle to its image under `zeroEquiv`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
theorem homologyπ_homologyZeroIso_hom :
    (chainComplex R R).homologyπ 0 ≫ (homologyZeroIso R).hom =
      (chainComplex R R).iCycles 0 ≫ (chainComplexXIso R R 0).hom ≫
        ModuleCat.ofHom (zeroEquiv R R).toLinearMap := by
  simp [homologyZeroIso]

/-- `homologyZeroIso` sends `r` back to the class of the degree-zero chain `r`. -/
@[simp]
theorem homologyZeroIso_inv_apply (r : R) :
    (homologyZeroIso R).inv r = (chainComplex R R).homologyπ 0
      (((chainComplex R R).iCyclesIso 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp))).inv
        ((chainComplexXIso R R 0).inv (tensor R R 0 fun _ ↦ r))) := by
  apply (ModuleCat.mono_iff_injective (homologyZeroIso R).hom).1 inferInstance
  rw [Iso.inv_hom_id_apply, homologyπ_homologyZeroIso_hom_apply,
    ← HomologicalComplex.iCyclesIso_hom _ 0 0 (by simp) ((chainComplex R R).shape _ _ (by simp)),
    Iso.inv_hom_id_apply]
  simp

open ComplexShape in
/-- The normalized Hochschild mixed complex of `R` over itself vanishes away from degree zero. -/
lemma isZero_mixedComplex_X {i : ℤ} (hi : i ≠ 0) : IsZero ((mixedComplex R R).complex.X i) := by
  rw [mixedComplex_complex]
  rcases lt_or_ge i 0 with h | h
  · exact (chainComplex R R).isZero_extend_embeddingDownNatDownInt_X h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (isZero_chainComplex_X_succ R m).of_iso
      ((chainComplex R R).extendXIso _ (embeddingDownNatDownInt_f (m + 1)))

/-- `(R, 0, 0)`: `R` in degree zero with `b = B = 0`, as a mixed complex. -/
noncomputable abbrev unitMixedComplex : MixedComplex (ModuleCat R) :=
  (MixedComplex.ofComplex _).obj
    ((HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj (ModuleCat.of R R))

open ComplexShape in
/-- The degree-zero identification of the normalized Hochschild mixed complex of `R` over itself
with `R`, through `zeroEquiv`. -/
noncomputable def mixedComplexXZeroIso : (mixedComplex R R).complex.X 0 ≅ ModuleCat.of R R :=
  eqToIso (by rw [mixedComplex_complex]; rfl) ≪≫
    (chainComplex R R).extendXIso _ (embeddingDownNatDownInt_f 0) ≪≫ chainComplexXIso R R 0 ≪≫
    (zeroEquiv R R).toModuleIso

/-- The normalized Hochschild mixed complex of `R` over itself is isomorphic to `(R, 0, 0)`. -/
noncomputable def mixedComplexIso : mixedComplex R R ≅ unitMixedComplex R :=
  MixedComplex.isoMk
    (HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ if h : i = 0 then
          (mixedComplex R R).complex.XIsoOfEq h ≪≫ mixedComplexXZeroIso R ≪≫
            (HomologicalComplex.singleObjXIsoOfEq _ 0 _ i h).symm
        else (isZero_mixedComplex_X R h).iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ h))
      (fun i j hij ↦ by
        by_cases h : i = 0
        · have hj : j ≠ 0 := by rw [ComplexShape.down_Rel] at hij; omega
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _
        · exact (isZero_mixedComplex_X R h).eq_of_src _ _))
    (fun i j ↦ by
      rw [MixedComplex.ofComplex_obj_B, comp_zero]
      by_cases hij : i + 1 = j
      · by_cases h : i = 0
        · exact ((HomologicalComplex.isZero_single_obj_X _ _ _ j (by omega)).eq_of_tgt _ _).symm
        · exact ((isZero_mixedComplex_X R h).eq_of_src _ _).symm
      · rw [(mixedComplex R R).shape_B i j hij, zero_comp])

/-- **Check** (RefinedTraceMethods §1.2): the mixed complex of `R` as an `R`-algebra is
quasi-isomorphic to `(R, 0, 0)`. -/
theorem quasiIso_mixedComplexIso :
    MixedComplex.quasiIso (ModuleCat R) (mixedComplexIso R).hom :=
  by
    rw [MixedComplex.mem_quasiIso_iff]
    have : IsIso (mixedComplexIso R).hom.hom :=
      inferInstanceAs (IsIso ((MixedComplex.forget _).map (mixedComplexIso R).hom))
    exact quasiIso_of_isIso _

end TauCeti.Examples.HochschildSelf
