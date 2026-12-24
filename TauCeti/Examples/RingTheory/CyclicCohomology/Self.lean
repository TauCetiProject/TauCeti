/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Single
public import TauCeti.Algebra.Homology.MixedComplex.DegreeZero
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex

/-!
# Hochschild, cyclic, negative cyclic and periodic cyclic homology of a ring over itself

The normalized Hochschild complex of a commutative ring `k` over itself is `k` in degree zero
and zero in positive degrees, since every tensor `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` with `n ≥ 1` equals
`a₁ (a₀ ⊗ 1 ⊗ a₂ ⊗ ⋯ ⊗ aₙ)`, which is degenerate.
Hence `HH₀(k/k) ≅ k`, `HHₙ(k/k) = 0` for `n ≥ 1`, and `B(1) = 0`. The normalized Hochschild
mixed complex of `k` over itself is isomorphic, hence quasi-isomorphic, to `(k, 0, 0)`: `k` in
degree zero with `b = B = 0`.

Since this mixed complex vanishes away from degree zero, its three totalizations compute the
cyclic, negative cyclic and periodic cyclic homology of `k` over itself:

* `HC_{2m}(k/k) ≅ k` for `m ≥ 0`, and `HC_n(k/k) = 0` for odd `n`;
* `HC⁻_{-2m}(k/k) ≅ k` for `m ≥ 0`, and `HC⁻_n(k/k) = 0` for `n > 0` and for odd `n`;
* `HP_{2m}(k/k) ≅ k` for every `m ∈ ℤ`, and `HP_n(k/k) = 0` for odd `n`.

Under these identifications the map `S : HC_{2m+2}(k/k) ⟶ HC_{2m}(k/k)` and multiplication by
`u : HC⁻_{-2m}(k/k) ⟶ HC⁻_{-2m-2}(k/k)` are the identity of `k`.

In particular `HC_2(k/k) ≅ k` while `HC⁻_2(k/k) = 0`: for a nonzero ring `k`, defining negative
cyclic homology with the direct-sum totalization over `k[u⁻¹]` instead of the product over `k⟦u⟧`
gives the wrong groups.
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

/-- The degree-zero identification of the normalized Hochschild mixed complex of `R` over itself
with `R`, through `zeroEquiv`. -/
noncomputable def mixedComplexXZeroIso : (mixedComplex R R).complex.X 0 ≅ ModuleCat.of R R :=
  eqToIso (congrArg (·.X 0) (mixedComplex_complex R R)) ≪≫
    (chainComplex R R).extendXIso _ (i' := 0) (by simp) ≪≫ chainComplexXIso R R 0 ≪≫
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

/-- The normalized Hochschild mixed complex of `R` over itself is quasi-isomorphic to
`(R, 0, 0)`. -/
theorem quasiIso_mixedComplexIso :
    MixedComplex.quasiIso (ModuleCat R) (mixedComplexIso R).hom := by
  rw [MixedComplex.mem_quasiIso_iff, mixedComplexIso, MixedComplex.isoMk_hom_hom]
  infer_instance

/-! ### Cyclic, negative cyclic and periodic cyclic homology of `R` over itself -/

/-- `HC_n(R/R) ≅ R` for `n = 2 m ≥ 0`: `r` corresponds to the class of `r` placed in the column
of `u ^ (-m)`. -/
noncomputable def cyclicHomologyIso (n : ℤ) (m : ℕ) (h : n = 2 * m) :
    (mixedComplex R R).cyclic.homology n ≅ ModuleCat.of R R :=
  MixedComplex.cyclicHomologyIsoOfIsZero (fun _ ↦ isZero_mixedComplex_X R) n m (by omega) ≪≫
    mixedComplexXZeroIso R

/-- The isomorphism `HC_n(R/R) ≅ R` sends the class of a cycle to its component in the column of
`u ^ (-m)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_cyclicHomologyIso_hom (n : ℤ) (m : ℕ) (h : n = 2 * m) :
    (mixedComplex R R).cyclic.homologyπ n ≫ (cyclicHomologyIso R n m h).hom =
      (mixedComplex R R).cyclic.iCycles n ≫
        (MixedComplex.cyclicXIsoOfIsZero (fun _ ↦ isZero_mixedComplex_X R) n m (by omega)).hom ≫
          (mixedComplexXZeroIso R).hom := by
  simp [cyclicHomologyIso]

/-- The map `S : HC_n(R/R) ⟶ HC_{n - 2}(R/R)` of Connes' `SBI` sequence is the identity of `R`
for `n = 2 (m + 1)`. -/
@[reassoc (attr := simp)]
theorem cyclicHomologyS_cyclicHomologyIso_hom (n : ℤ) (m : ℕ) (h : n = 2 * (m + 1)) :
    (mixedComplex R R).cyclicHomologyS n ≫ (cyclicHomologyIso R (n - 2) m (by omega)).hom =
      (cyclicHomologyIso R n (m + 1) (by push_cast; omega)).hom := by
  simp only [cyclicHomologyIso, Iso.trans_hom]
  exact MixedComplex.cyclicHomologyS_cyclicHomologyIsoOfIsZero_hom_assoc _ n m (by omega) _

/-- `HC_n(R/R) = 0` for odd `n`. -/
theorem isZero_cyclic_homology_of_odd {n : ℤ} (hn : Odd n) :
    IsZero ((mixedComplex R R).cyclic.homology n) :=
  MixedComplex.isZero_cyclic_homology_of_isZero (fun _ ↦ isZero_mixedComplex_X R) fun i ↦ by
    obtain ⟨k, rfl⟩ := hn
    omega

/-- `HC⁻_n(R/R) ≅ R` for `n = -2 m ≤ 0`: `r` corresponds to the class of `r` as the coefficient
of `u ^ m`. -/
noncomputable def negativeCyclicHomologyIso (n : ℤ) (m : ℕ) (h : n = -(2 * m)) :
    (mixedComplex R R).negativeCyclic.homology n ≅ ModuleCat.of R R :=
  MixedComplex.negativeCyclicHomologyIsoOfIsZero (fun _ ↦ isZero_mixedComplex_X R) n m
      (by omega) ≪≫
    mixedComplexXZeroIso R

/-- The isomorphism `HC⁻_n(R/R) ≅ R` sends the class of a cycle to its coefficient of `u ^ m`. -/
@[reassoc (attr := simp)]
lemma homologyπ_negativeCyclicHomologyIso_hom (n : ℤ) (m : ℕ) (h : n = -(2 * m)) :
    (mixedComplex R R).negativeCyclic.homologyπ n ≫ (negativeCyclicHomologyIso R n m h).hom =
      (mixedComplex R R).negativeCyclic.iCycles n ≫ (mixedComplex R R).negativeCyclicπ n m ≫
        ((mixedComplex R R).complex.XIsoOfEq (by omega)).hom ≫ (mixedComplexXZeroIso R).hom := by
  simp [negativeCyclicHomologyIso]

/-- The map `u : HC⁻_n(R/R) ⟶ HC⁻_{n - 2}(R/R)` is the identity of `R` for `n = -2 m`. -/
@[reassoc (attr := simp)]
theorem negativeCyclicHomologyU_negativeCyclicHomologyIso_hom (n : ℤ) (m : ℕ)
    (h : n = -(2 * m)) :
    (mixedComplex R R).negativeCyclicHomologyU n ≫
        (negativeCyclicHomologyIso R (n - 2) (m + 1) (by push_cast; omega)).hom =
      (negativeCyclicHomologyIso R n m h).hom := by
  simp only [negativeCyclicHomologyIso, Iso.trans_hom]
  exact MixedComplex.negativeCyclicHomologyU_negativeCyclicHomologyIsoOfIsZero_hom_assoc _ n m
    (by omega) _

/-- `HC⁻_n(R/R) = 0` for `n > 0`. -/
theorem isZero_negativeCyclic_homology_of_pos {n : ℤ} (hn : 0 < n) :
    IsZero ((mixedComplex R R).negativeCyclic.homology n) :=
  MixedComplex.isZero_negativeCyclic_homology_of_isZero (fun _ ↦ isZero_mixedComplex_X R)
    fun i ↦ by omega

/-- `HC⁻_n(R/R) = 0` for odd `n`. -/
theorem isZero_negativeCyclic_homology_of_odd {n : ℤ} (hn : Odd n) :
    IsZero ((mixedComplex R R).negativeCyclic.homology n) :=
  MixedComplex.isZero_negativeCyclic_homology_of_isZero (fun _ ↦ isZero_mixedComplex_X R)
    fun i ↦ by
      obtain ⟨k, rfl⟩ := hn
      omega

/-- `HP_n(R/R) ≅ R` for every even `n = 2 m`, `m ∈ ℤ`: `r` corresponds to the class of `r` as the
coefficient of `u ^ (-m)`. -/
noncomputable def periodicCyclicHomologyIso (n m : ℤ) (h : n = 2 * m) :
    (mixedComplex R R).periodicCyclic.homology n ≅ ModuleCat.of R R :=
  MixedComplex.periodicCyclicHomologyIsoOfIsZero (fun _ ↦ isZero_mixedComplex_X R) n m h ≪≫
    mixedComplexXZeroIso R

/-- The isomorphism `HP_n(R/R) ≅ R` sends the class of a cycle to its coefficient of
`u ^ (-m)`. -/
@[reassoc (attr := simp)]
lemma homologyπ_periodicCyclicHomologyIso_hom (n m : ℤ) (h : n = 2 * m) :
    (mixedComplex R R).periodicCyclic.homologyπ n ≫ (periodicCyclicHomologyIso R n m h).hom =
      (mixedComplex R R).periodicCyclic.iCycles n ≫
        (MixedComplex.periodicCyclicXIsoOfIsZero (fun _ ↦ isZero_mixedComplex_X R) n m h).hom ≫
          (mixedComplexXZeroIso R).hom := by
  simp [periodicCyclicHomologyIso]

/-- `HP_n(R/R) = 0` for odd `n`. -/
theorem isZero_periodicCyclic_homology_of_odd {n : ℤ} (hn : Odd n) :
    IsZero ((mixedComplex R R).periodicCyclic.homology n) :=
  MixedComplex.isZero_periodicCyclic_homology_of_isZero (fun _ ↦ isZero_mixedComplex_X R) hn

/-- `HC_2(R/R) ≅ R` whereas `HC⁻_2(R/R) = 0`, so the cyclic and negative cyclic totalizations
differ for `R` over itself as soon as `R` is nonzero. -/
example : Nonempty ((mixedComplex R R).cyclic.homology 2 ≅ ModuleCat.of R R) ∧
    IsZero ((mixedComplex R R).negativeCyclic.homology 2) :=
  ⟨⟨cyclicHomologyIso R 2 1 (by norm_num)⟩, isZero_negativeCyclic_homology_of_pos R (by norm_num)⟩

end TauCeti.Examples.HochschildSelf
