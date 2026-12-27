/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.Algebra.Homology.ModuleCat.Single
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport

/-!
# A torsion module in degree zero is not K-flat

For `1 < n`, the augmentation of the two-term free resolution of `ℤ/n` has acyclic
mapping cone. After tensoring with `ℤ/n`, multiplication by `n` vanishes and the
source of the augmentation has nonzero cohomology in degree `-1`. The tensor of the
cone therefore fails to be acyclic.

## References

* The Stacks Project, More on Algebra, Section 15.60 (Tag 06XZ), K-flat complexes.
* C. A. Weibel, *An Introduction to Homological Algebra*, Calculation 3.1.1.
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex ZeroObject

namespace CochainComplex

-- The terms must reduce to ℤ for the element calculations in the two proofs below.
/-- The regular module in degrees -1 and 0, and zero elsewhere. -/
private noncomputable abbrev zmodTerms (i : ℤ) : ModuleCat ℤ :=
  if i = -1 ∨ i = 0 then ModuleCat.of ℤ ℤ else 0

/-- The only possible nonzero differential starts in degree -1. -/
private noncomputable abbrev zmodDifferential (n : ℕ) (i : ℤ) :
    zmodTerms i ⟶ zmodTerms (i + 1) :=
  if h : i = -1 then by
    subst i
    exact ModuleCat.ofHom (LinearMap.mulLeft ℤ (n : ℤ))
  else 0

/-- The two-term free resolution before augmentation, with multiplication by n. -/
private noncomputable abbrev zmodResolution (n : ℕ) : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of zmodTerms (zmodDifferential n) (fun i ↦ by
    by_cases h : i = -1
    · subst i
      simp [zmodDifferential]
    · simp [zmodDifferential, h])

/-- The nonzero differential in the free resolution. -/
private theorem zmodResolution_d (n : ℕ) :
    (zmodResolution n).d (-1) 0 = ModuleCat.ofHom (LinearMap.mulLeft ℤ (n : ℤ)) := by
  exact CochainComplex.of_d zmodTerms (zmodDifferential n) (-1)

/-- The free complex is exact outside degree zero. -/
private theorem zmodResolution_exactAt {n : ℕ} (hn : 1 < n) (i : ℤ) (hi : i ≠ 0) :
    (zmodResolution n).ExactAt i := by
  let P := zmodResolution n
  -- P is the local abbreviation for the resolution.
  change P.ExactAt i
  by_cases h : i = -1
  · subst i
    have hp := ComplexShape.up_mk (-2 : ℤ) (-1) rfl
    have hs := ComplexShape.up_mk (-1 : ℤ) 0 rfl
    rw [P.exactAt_iff' _ _ _ (ComplexShape.prev_eq' _ hp) (ComplexShape.next_eq' _ hs),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    -- The short complex at -1 uses the differential of P by definition.
    change P.d (-1) 0 x = 0 at hx
    rw [zmodResolution_d] at hx
    -- The underlying module of Z is ℤ.
    change ℤ at x
    have hx' : (n : ℤ) * x = 0 := hx
    have : x = 0 := (mul_eq_zero.mp hx').resolve_left (by exact_mod_cast hn.ne_zero)
    exact ⟨0, (map_zero _).trans this.symm⟩
  apply ExactAt.of_isZero
  -- P.X is the local function zmodTerms by construction.
  change IsZero (if i = -1 ∨ i = 0 then ModuleCat.of ℤ ℤ else 0)
  simpa [h, hi] using (isZero_zero (ModuleCat ℤ))

/-- Reduction in degree zero gives a quasi-isomorphism to the stalk. -/
private theorem zmodResolution_quasiIso {n : ℕ} (hn : 1 < n) :
    ∃ π : zmodResolution n ⟶ (single _ (.up ℤ) 0).obj (ModuleCat.of ℤ (ZMod n)),
      QuasiIso π := by
  let M := ModuleCat.of ℤ (ZMod n)
  let Z := ModuleCat.of ℤ ℤ
  let P := zmodResolution n
  let mul : Z ⟶ Z := ModuleCat.ofHom (LinearMap.mulLeft ℤ (n : ℤ))
  have hd : P.d (-1) 0 = mul := zmodResolution_d n
  have hd₀ : P.d 0 1 = 0 := by
    exact CochainComplex.of_d zmodTerms (zmodDifferential n) 0
  let q : Z ⟶ M := ModuleCat.ofHom (Int.castRingHom (ZMod n)).toAddMonoidHom.toIntLinearMap
  -- The local definitions of X and d reduce at the specified degrees, and the
  -- module maps act on elements by their underlying linear maps.
  have hq : ∀ i, (ComplexShape.up ℤ).Rel i 0 → P.d i 0 ≫ q = 0 := by
    intro i hi
    -- The relation of the up shape is successor by definition.
    have : i = -1 := by change i + 1 = 0 at hi; omega
    subst i
    rw [hd]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    -- The term of P at -1 is Z, and q is integer reduction by definition.
    change ℤ at x
    change ((n * x : ℤ) : ZMod n) = 0
    simp
  let π := mkHomToSingle (K := P) (j := 0) q hq
  refine ⟨π, ?_⟩
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst i
    rw [moduleCat_quasiIsoAt_iff π 0]
    have hπ₀ : ∀ x : ℤ, π.f 0 x = (x : ZMod n) := fun _ ↦ rfl
    constructor
    · intro y _
      obtain ⟨x, hx⟩ := ZMod.intCast_surjective y
      refine ⟨x, ?_, 0, ?_⟩
      · simp [hd₀]
      · rw [single_obj_d, hπ₀, hx, sub_self]
        exact map_zero _
    · intro x _ b hb
      rw [single_obj_d, hπ₀] at hb
      obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp hb.symm
      refine ⟨a, ?_⟩
      -- The preceding degree 0 - 1 is definitionally -1.
      change P.d (-1) 0 a = x
      rw [hd]
      exact ha.symm
  rw [quasiIsoAt_iff_exactAt' π i (exactAt_single_obj (.up ℤ) 0 M i hi)]
  exact zmodResolution_exactAt hn i hi

/-- After reduction, the class of the tensor of the units survives in degree -1. -/
private theorem zmodResolution_not_exactAt {n : ℕ} (hn : 1 < n) :
    ¬ (((tensorLeft (ModuleCat.of ℤ (ZMod n))).mapHomologicalComplex (.up ℤ)).obj
      (zmodResolution n)).ExactAt (-1) := by
  let M := ModuleCat.of ℤ (ZMod n)
  let Z := ModuleCat.of ℤ ℤ
  let P := zmodResolution n
  let mul : Z ⟶ Z := ModuleCat.ofHom (LinearMap.mulLeft ℤ (n : ℤ))
  have hd : P.d (-1) 0 = mul := zmodResolution_d n
  have hd₂ : P.d (-2) (-1) = 0 := by
    exact CochainComplex.of_d zmodTerms (zmodDifferential n) (-2)
  let T := tensorLeft M
  let G := T.mapHomologicalComplex (.up ℤ)
  intro hx
  have hp := ComplexShape.up_mk (-2 : ℤ) (-1) rfl
  have hs := ComplexShape.up_mk (-1 : ℤ) 0 rfl
  rw [(G.obj P).exactAt_iff' _ _ _ (ComplexShape.prev_eq' _ hp) (ComplexShape.next_eq' _ hs),
    ShortComplex.moduleCat_exact_iff] at hx
  let y : ↥(M ⊗ Z) := (1 : ZMod n) ⊗ₜ[ℤ] (1 : ℤ)
  -- The termwise tensor functor applies the whiskered differential by definition.
  have hy : (G.obj P).d (-1) 0 y = 0 := by
    change (M ◁ P.d (-1) 0).hom y = 0
    rw [hd, ModuleCat.hom_whiskerLeft]
    -- The tensor y is the pure tensor of the two units.
    change mul.hom.lTensor M ((1 : ZMod n) ⊗ₜ[ℤ] (1 : ℤ)) = 0
    rw [LinearMap.lTensor_tmul]
    -- The linear map mul is multiplication by n by definition.
    change (1 : ZMod n) ⊗ₜ[ℤ] ((n : ℤ) * 1) = 0
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul]
    simp [zsmul_eq_mul]
  -- The incoming differential is T.map by construction of G.
  obtain ⟨b, hb⟩ := hx y hy
  -- The short complex of G.obj P uses this map by definition.
  change T.map (P.d (-2) (-1)) b = y at hb
  rw [hd₂, Functor.map_zero] at hb
  have h01 := congrArg (fun z : ↥(M ⊗ Z) ↦ (ρ_ M).hom z) hb
  have : Fact (1 < n) := ⟨hn⟩
  -- The tensor y is the pure tensor of the two units.
  change (ρ_ M).hom 0 = (ρ_ M).hom ((1 : ZMod n) ⊗ₜ[ℤ] (1 : ℤ)) at h01
  rw [map_zero, ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h01
  exact one_ne_zero (show (1 : ZMod n) = 0 from h01.symm)


/-- The module `ℤ/n` in degree zero is not K-flat over `ℤ` for every `n > 1`. -/
theorem not_isKFlat_single_zmod {n : ℕ} (hn : 1 < n) :
    ¬ IsKFlat ((single (ModuleCat ℤ) (.up ℤ) 0).obj (ModuleCat.of ℤ (ZMod n))) := by
  intro hK
  let M := ModuleCat.of ℤ (ZMod n)
  obtain ⟨π, hπ⟩ := zmodResolution_quasiIso hn
  have hc := (quasiIso_iff_acyclic_mappingCone π).mp hπ
  let T := tensorLeft M
  let G := T.mapHomologicalComplex (.up ℤ)
  have he := hK.acyclic_tensor (mappingCone π) hc
  have ha : (mappingCone (G.map π)).Acyclic := by
    intro i
    exact ExactAt.of_iso (ExactAt.of_iso (he i)
      (((curriedTensor _).mapBifunctorSingleRowZeroNatIso M).app (mappingCone π)))
      (mappingCone.mapHomologicalComplexIso π T)
  have hT := (quasiIso_iff_acyclic_mappingCone (G.map π)).mpr ha
  have hz : (G.obj ((single _ (.up ℤ) 0).obj M)).ExactAt (-1) :=
    ExactAt.of_iso (exactAt_single_obj (.up ℤ) 0 (T.obj M) (-1) (by decide))
      ((singleMapHomologicalComplex T (.up ℤ) 0).app M).symm
  have hx := (quasiIsoAt_iff_exactAt' (G.map π) (-1) hz).mp (hT.quasiIsoAt (-1))
  exact zmodResolution_not_exactAt hn hx

end CochainComplex
