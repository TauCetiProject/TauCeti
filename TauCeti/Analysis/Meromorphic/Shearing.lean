/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.ScaleRoots
import TauCeti.Analysis.Meromorphic.OrderFiltration
import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Shearing of holomorphically invertible q-difference systems

Over the holomorphic stalk at zero, a meromorphic gauge can move the eigenvalues of the
constant term into the fundamental annulus. For an elementary shear, a constant change of
basis puts an eigenline in a coordinate direction. Multiplying that coordinate by the local
parameter multiplies its eigenvalue by `q`. The vanishing entries in its column supply the
divisibility needed for the new system and its inverse to be holomorphic.

See J. Sauloy, *Systèmes aux q-différences singuliers réguliers*, §1.1.3, for the shearing
argument. We use `TauCeti.exists_smul_eq_of_ne_zero` to move an eigenvector into a coordinate line
and `TauCeti.existsUnique_norm_zpow_mul_mem_Ioc` to choose the shift for each root.
The resulting matrices provide the starting point for nonresonant constant reduction.
-/

public noncomputable section

open scoped Manifold
open CategoryTheory Filter IsManifold Matrix Polynomial Topology

namespace Matrix.GeneralLinearGroup

open TauCeti TauCeti.holomorphicStructureSheaf

private abbrev HolomorphicStalk := ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))

local notation "𝒪" => HolomorphicStalk
local notation "K" => meromorphicGerms ℂ (0 : ℂ)
local notation "ι₀" => toMeromorphicGerms (0 : ℂ)
local notation "ev₀" => eval 𝓘(ℂ) ℂ (0 : ℂ)
local notation "σ₀" q => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (meromorphicGerms.rescale q))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "z₀" => OpenPartialHomeomorph.holomorphicCoordinateGerm (chartAt ℂ (0 : ℂ))
  (chart_mem_maximalAtlas 0) 0 (mem_chart_source ℂ 0)
local notation "c₀" => RingHom.comp (ConcreteCategory.hom (C := CommRingCat) (TopCat.Presheaf.germ
  (TopCat.Sheaf.presheaf (holomorphicStructureSheaf 𝓘(ℂ) ℂ)) ⊤ (0 : ℂ)
  (TopologicalSpace.Opens.mem_top _))) (algebraMap ℂ _)

private theorem rescale_map_constant (q : ℂˣ) :
    (σ₀ q).comp ((ι₀).comp c₀) = (ι₀).comp c₀ := by
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply, toMeromorphicGerms_germ_algebraMap 0 ⊤ trivial]
  exact (meromorphicGerms.rescale q).commutes c

/-- Meromorphic gauge transformations of `q`-difference systems compose: if `G` transforms `A` into
`B` and `H` transforms `B` into `D`, then `H * G` transforms `A` into `D`. -/
theorem gauge_trans (q : ℂˣ) {A B D G H : GL ι K}
    (hG : map (σ₀ q) G * A = B * G) (hH : map (σ₀ q) H * B = D * H) :
    map (σ₀ q) (H * G) * A = D * (H * G) := by
  rw [map_mul, mul_assoc, hG, ← mul_assoc, hH, mul_assoc]

/-- Meromorphic gauge transformations of `q`-difference systems can be inverted: if `G` transforms
`A` into `B`, then `G⁻¹` transforms `B` into `A`. -/
theorem gauge_symm (q : ℂˣ) {A B G : GL ι K} (hG : map (σ₀ q) G * A = B * G) :
    map (σ₀ q) G⁻¹ * B = A * G⁻¹ := by
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, hG]

private theorem zero_notMem_eval_roots (A : GL ι 𝒪) :
    (0 : ℂ) ∉ (A.val.map ev₀).charpoly.roots := fun h ↦
  spectrum.zero_notMem ℂ (map ev₀ A).isUnit
    (mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_of_mem_roots h))

private theorem exists_gl_of_zero_notMem_eval_roots (B : Matrix ι ι 𝒪)
    (hB : (0 : ℂ) ∉ (B.map ev₀).charpoly.roots) : ∃ U : GL ι 𝒪, U.val = B := by
  have hdet : (B.map ev₀).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← spectrum.zero_notMem_iff (R := ℂ),
      mem_spectrum_iff_isRoot_charpoly]
    exact fun h ↦ hB ((mem_roots (charpoly_monic _).ne_zero).mpr h)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  exact ⟨mk'' B ((isUnit_stalk_iff _ _ _).mpr hdet), rfl⟩

private theorem exists_constant_conj_column (A : GL ι 𝒪) {a : ℂ}
    (ha : a ∈ (A.val.map ev₀).charpoly.roots) :
    ∃ (P : GL ι ℂ) (i : ι), ∀ j,
      ((map c₀ P * A * (map c₀ P)⁻¹).val.map ev₀) j i =
        if j = i then a else 0 := by
  let C := A.val.map ev₀
  have hC : Module.End.HasEigenvalue C.mulVecLin a := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_mulVecLin]
    exact mem_spectrum_iff_isRoot_charpoly.mpr (isRoot_of_mem_roots ha)
  obtain ⟨v, hv⟩ := hC.exists_hasEigenvector
  have hv₀ := (Module.End.hasEigenvector_iff.mp hv).2
  obtain ⟨i, -⟩ := Function.ne_iff.mp hv₀
  obtain ⟨P, hP⟩ := exists_smul_eq_of_ne_zero hv₀
    (Pi.single_ne_zero_iff.mpr (one_ne_zero : (1 : ℂ) ≠ 0))
  have hp : P.val *ᵥ v = Pi.single i 1 := by
    simpa only [Units.smul_def, Matrix.smul_eq_mulVec] using hP
  have hinv : P⁻¹.val *ᵥ Pi.single i 1 = v := by
    rw [← hp, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hcomp : (ev₀).comp c₀ = RingHom.id ℂ := by
    ext c
    simp only [RingHom.comp_apply, eval_germ, holomorphicStructureSheaf.algebraMap_apply,
      RingHom.id_apply]
  have hred : map ev₀ (map c₀ P) = P := by
    rw [← map_comp_apply, ← map_comp, hcomp, map_id, MonoidHom.id_apply]
  refine ⟨P, i, fun j ↦ ?_⟩
  have hval : (map c₀ P * A * (map c₀ P)⁻¹).val.map ev₀ =
      P.val * C * P⁻¹.val := by
    rw [← val_map_apply, map_mul, map_mul, map_inv, hred]
    simp only [Units.val_mul, C, val_map_apply]
  have hcol : (P.val * C * P⁻¹.val) *ᵥ Pi.single i 1 = a • Pi.single i 1 := by
    have hev : C *ᵥ v = a • v := hv.apply_eq_smul
    rw [← mulVec_mulVec, hinv, ← mulVec_mulVec, hev, mulVec_smul, hp]
  rw [hval]
  simpa only [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_one, mul_zero, mul_ite, eq_comm] using congrFun hcol j

/-- The diagonal of the meromorphic gauge for a shear in the `i`-th coordinate. -/
private def shearDiagonal (i : ι) (j : ι) : Kˣ :=
  if j = i then Units.mk0 _ (meromorphicGerms.coordinate_ne_zero (0 : ℂ)) else 1

/-- The transformed matrix, using `v` as the quotients by the local coordinate in column `i`. -/
private def coordinateShearMatrix (A : Matrix ι ι 𝒪) (q : ℂˣ) (i : ι)
    (v : ∀ j, j ≠ i → 𝒪) : Matrix ι ι 𝒪 :=
  of fun j k ↦ if hj : j = i then
    if k = i then c₀ q * A j k else c₀ q * z₀ * A j k
  else if k = i then v j hj else A j k

omit [Fintype ι] in
private theorem coordinateShearMatrix_entry (A : Matrix ι ι 𝒪) (q : ℂˣ) (i : ι)
    (v : ∀ j, j ≠ i → 𝒪) (hv : ∀ j (hj : j ≠ i), A j i = z₀ * v j hj) (j k : ι) :
    (σ₀ q) (shearDiagonal i j : K) * ι₀ (A j k) =
      ι₀ (coordinateShearMatrix A q i v j k) * (shearDiagonal i k : K) := by
  have hz : ι₀ z₀ = meromorphicGerms.coordinate 0 := by
    simp only [chartAt_self_eq]
    exact toMeromorphicGerms_holomorphicCoordinateGerm_refl 0 _ _
  have hd : (σ₀ q) (meromorphicGerms.coordinate 0) = ι₀ (c₀ q) * meromorphicGerms.coordinate 0 := by
    rw [RingHom.comp_apply, toMeromorphicGerms_germ_algebraMap 0 ⊤ trivial]
    exact meromorphicGerms.rescale_coordinate q
  simp only [coordinateShearMatrix, shearDiagonal, of_apply]
  split_ifs with hj hk hk
  · simp only [Units.val_mk0, hd, map_mul]
    ac_rfl
  · simp only [Units.val_mk0, Units.val_one, hd, map_mul, hz, mul_one]
  · subst k
    simp only [Units.val_one, Units.val_mk0, map_one, one_mul, hv _ hj, map_mul, hz]
    exact mul_comm _ _
  · simp

private theorem exists_coordinate_shear (A : GL ι 𝒪) (q : ℂˣ) (i : ι) (a : ℂ)
    (hi : ∀ j, (A.val.map ev₀) j i = if j = i then a else 0) :
    ∃ (G : GL ι K) (B : GL ι 𝒪) (s : Multiset ℂ),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        (A.val.map ev₀).charpoly.roots = a ::ₘ s ∧
        (B.val.map ev₀).charpoly.roots = ((q : ℂ) * a) ::ₘ s := by
  classical
  choose v hv using fun j (hj : j ≠ i) ↦
    ((chartAt ℂ (0 : ℂ)).holomorphicCoordinateGerm_dvd_iff_eval_eq_zero _
      _ (mem_chart_source ℂ 0) (A.val j i)).mpr (by simpa [hj] using hi j)
  let B := coordinateShearMatrix A.val q i v
  have hB (j : ι) : (B.map ev₀) i j = if j = i then (q : ℂ) * a else 0 := by
    have hii : ev₀ (A.val i i) = a := by simpa using hi i
    by_cases hj : j = i
    · simp only [B, Matrix.map_apply, coordinateShearMatrix, of_apply, hj, ↓reduceDIte, ↓reduceIte,
        map_mul, hii, RingHom.comp_apply, eval_germ, holomorphicStructureSheaf.algebraMap_apply]
    · simp [B, coordinateShearMatrix, hj]
  let C := A.val.map ev₀
  let D := B.map ev₀
  let S := C.toBlock (· ≠ i) (· ≠ i)
  have hblock : Dᵀ.toBlock (· ≠ i) (· ≠ i) = Sᵀ := by
    ext j k : 1
    simp [D, B, S, C, coordinateShearMatrix, j.property, k.property]
  have hsA : C.charpoly.roots = a ::ₘ S.charpoly.roots := by
    rw [C.roots_charpoly_eq_cons_of_column (i := i) (fun j hj ↦ by simpa [C, hj] using hi j)]
    simp [C, S, show ev₀ (A.val i i) = a by simpa using hi i]
  have hsB : D.charpoly.roots = ((q : ℂ) * a) ::ₘ S.charpoly.roots := by
    have h := roots_charpoly_eq_cons_of_column Dᵀ (i := i) (fun j hj ↦ by simpa [D, hj] using hB j)
    rw [charpoly_transpose, hblock, charpoly_transpose] at h
    simpa [D, show ev₀ (B i i) = (q : ℂ) * a by simpa using hB i] using h
  have hzero : (0 : ℂ) ∉ D.charpoly.roots := by
    have hs₀ : (0 : ℂ) ∉ C.charpoly.roots := zero_notMem_eval_roots A
    rw [hsA, Multiset.mem_cons, not_or] at hs₀
    simpa [hsB, Multiset.mem_cons, mul_eq_zero, q.ne_zero, eq_comm] using hs₀
  obtain ⟨U, hU⟩ := exists_gl_of_zero_notMem_eval_roots B hzero
  refine ⟨diagGL (shearDiagonal i), U, S.charpoly.roots, ?_, hsA, hU ▸ hsB⟩
  apply Units.ext
  simp only [Units.val_mul, val_map_apply, hU, diagGL_coe, diagonal_map (map_zero (σ₀ q))]
  ext j k : 1
  simpa only [diagonal_mul, mul_diagonal, Matrix.map_apply] using
    coordinateShearMatrix_entry A.val q i v hv j k

/-- An elementary meromorphic shear changes one occurrence of the eigenvalue `a` into `q * a`.
Both the original and the transformed system matrices are invertible over the holomorphic stalk,
and their remaining characteristic roots agree with multiplicities. -/
theorem exists_shear_charpoly_roots
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ) {a : ℂ}
    (ha : a ∈ (A.val.map ev₀).charpoly.roots) :
    ∃ (G : GL ι K) (B : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)))
      (s : Multiset ℂ),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        (A.val.map ev₀).charpoly.roots = a ::ₘ s ∧
        (B.val.map ev₀).charpoly.roots = ((q : ℂ) * a) ::ₘ s := by
  obtain ⟨P, i, hi⟩ := exists_constant_conj_column A ha
  let P' := map c₀ P
  let A' := P' * A * P'⁻¹
  obtain ⟨G, B, s, hG, hs, hB⟩ := exists_coordinate_shear A' q i a hi
  refine ⟨G * map ι₀ P', B, s, ?_, ?_, hB⟩
  · have hP : map (σ₀ q) (map ι₀ P') = map ι₀ P' := by
      simpa only [P', map_comp, MonoidHom.comp_apply] using
        congrArg (fun f : ℂ →+* K ↦ map f P) (rescale_map_constant q)
    have hA : map ι₀ P' * map ι₀ A = map ι₀ A' * map ι₀ P' := by
      simp [A', mul_assoc]
    exact gauge_trans q (G := map ι₀ P') (H := G) (by simpa only [hP] using hA) hG
  · have hχ : (A'.val.map ev₀).charpoly = (A.val.map ev₀).charpoly := by
      rw [← val_map_apply, ← val_map_apply]
      simpa only [A', map_mul, map_inv, Units.val_mul, coe_inv] using
        charpoly_units_conj (map ev₀ P') (map ev₀ A).val
    rwa [hχ] at hs

private theorem exists_scalar_shear (A : GL ι 𝒪) (q : ℂˣ) (m : ℤ) :
    ∃ (G : GL ι K) (B : GL ι 𝒪),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        (B.val.map ev₀).charpoly.roots =
          (A.val.map ev₀).charpoly.roots.map (fun a ↦ (q : ℂ) ^ m * a) := by
  let z := Units.mk0 _ (meromorphicGerms.coordinate_ne_zero (0 : ℂ))
  let c := Units.map (c₀ : ℂ →* 𝒪) q
  refine ⟨scalar ι (z ^ m), scalar ι (c ^ m) * A, ?_, ?_⟩
  · have hz : Units.map (σ₀ q : K →* K) z = Units.map (ι₀ : 𝒪 →* K) c * z := by
      apply Units.ext
      simp [z, c, toMeromorphicGerms_germ_algebraMap 0 ⊤ trivial]
    have hm : Units.map (σ₀ q : K →* K) (z ^ m) =
        Units.map (ι₀ : 𝒪 →* K) (c ^ m) * z ^ m := by
      simp only [map_zpow, hz, mul_zpow]
    have hg : map (σ₀ q) (scalar ι (z ^ m)) =
        map ι₀ (scalar ι (c ^ m)) * scalar ι (z ^ m) := by
      rw [map_scalar, map_scalar, ← map_mul]
      exact congrArg (scalar ι) hm
    rw [hg, mul_assoc, scalar_commute (z ^ m), ← mul_assoc, ← map_mul]
  · have hc : Units.map (ev₀ : 𝒪 →* ℂ) c = q := by
      apply Units.ext
      simp only [c, Units.coe_map, MonoidHom.coe_ofClass, RingHom.comp_apply, eval_germ,
        holomorphicStructureSheaf.algebraMap_apply]
    have hcm : map ev₀ (scalar ι (c ^ m)) = scalar ι (q ^ m) := by
      rw [map_scalar]
      exact congrArg (scalar ι) ((map_zpow (Units.map (ev₀ : 𝒪 →* ℂ)) c m).trans
        (congrArg (· ^ m) hc))
    have hmat : (scalar ι (c ^ m) * A).val.map ev₀ = ((q : ℂ) ^ m) • (A.val.map ev₀) := by
      rw [← val_map_apply, map_mul, hcm, coe_scalar_mul]
      simp [val_map_apply, Units.val_zpow_eq_zpow_val]
    rw [hmat, charpoly_smul_eq_scaleRoots,
      roots_scaleRoots _ ((isUnit_iff_ne_zero).2 (zpow_ne_zero _ q.ne_zero))]

private theorem exists_shear_of_root_powers (A : GL ι 𝒪) (q : ℂˣ)
    (s : Multiset (ℂ × ℕ)) (hs : (A.val.map ev₀).charpoly.roots = s.map Prod.fst)
    (h : ∀ p ∈ s, ‖(q : ℂ)‖ < ‖(q : ℂ) ^ p.2 * p.1‖ ∧ ‖(q : ℂ) ^ p.2 * p.1‖ ≤ 1) :
    ∃ (G : GL ι K) (B : GL ι 𝒪),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        ∀ a ∈ (B.val.map ev₀).charpoly.roots, ‖(q : ℂ)‖ < ‖a‖ ∧ ‖a‖ ≤ 1 := by
  classical
  -- The second coordinate counts how many elementary shears this occurrence still needs.
  induction hn : (s.map Prod.snd).sum using Nat.strong_induction_on generalizing A s with
  | ind n ih =>
    by_cases hdone : ∀ p ∈ s, (p : ℂ × ℕ).2 = 0
    · refine ⟨1, A, by simp, fun a ha ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (hs ▸ ha)
      simpa only [hdone p hp, pow_zero, one_mul] using h p hp
    · push Not at hdone
      obtain ⟨⟨a, k⟩, hk, hk₀⟩ := hdone
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
      let t := s.erase (a, k + 1)
      have ht : (a, k + 1) ::ₘ t = s := Multiset.cons_erase hk
      have ha : a ∈ (A.val.map ev₀).charpoly.roots := hs ▸ Multiset.mem_map_of_mem Prod.fst hk
      obtain ⟨G, B, u, hG, hu, hB⟩ := A.exists_shear_charpoly_roots q ha
      have hut : u = t.map Prod.fst := by
        simpa only [← ht, Multiset.map_cons, Multiset.cons_inj_right] using hu.symm.trans hs
      let s' := ((q : ℂ) * a, k) ::ₘ t
      have hs' : (B.val.map ev₀).charpoly.roots = s'.map Prod.fst := by simp [hB, s', hut]
      have h' (p : ℂ × ℕ) (hp : p ∈ s') :
          ‖(q : ℂ)‖ < ‖(q : ℂ) ^ p.2 * p.1‖ ∧ ‖(q : ℂ) ^ p.2 * p.1‖ ≤ 1 := by
        rcases Multiset.mem_cons.mp hp with rfl | hp
        · simpa only [pow_succ, mul_assoc] using h (a, k + 1) hk
        · exact h p (Multiset.mem_of_mem_erase hp)
      have hlt : (s'.map Prod.snd).sum < n := by
        rw [← hn, ← ht]
        simp [s']
      obtain ⟨H, D, hH, hD⟩ := ih _ hlt B s' hs' h' rfl
      exact ⟨H * G, D, gauge_trans q hG hH, hD⟩

/-- A holomorphically invertible q-difference system admits a meromorphic gauge to a
holomorphically invertible system whose constant term has characteristic roots in
`‖q‖ < ‖a‖ ≤ 1`. The construction permits repeated eigenvalues and nontrivial Jordan blocks. -/
theorem exists_shear_forall_charpoly_roots_norm_mem_Ioc
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hq : ‖(q : ℂ)‖ < 1) :
    ∃ (G : GL ι K) (B : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        ∀ a ∈ (B.val.map ev₀).charpoly.roots, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1 := by
  classical
  have hn (a : ℂ) : ∃ k : ℤ,
      a ≠ 0 → ‖(q : ℂ)‖ < ‖(q : ℂ) ^ k * a‖ ∧ ‖(q : ℂ) ^ k * a‖ ≤ 1 := by
    by_cases ha : a = 0
    · exact ⟨0, fun h ↦ False.elim (h ha)⟩
    · obtain ⟨k, hk, -⟩ := existsUnique_norm_zpow_mul_mem_Ioc q (Units.mk0 a ha) hq
      exact ⟨k, fun _ ↦ by simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_mk0] using hk⟩
  choose k hk using hn
  let r := (A.val.map ev₀).charpoly.roots
  -- Move all exponents first by one scalar shear so the remaining shifts are nonnegative.
  let N := (r.map (fun a ↦ (-k a).toNat)).sum
  obtain ⟨G, B, hG, hB⟩ := exists_scalar_shear A q (-N : ℤ)
  let s := r.map (fun a ↦ ((q : ℂ) ^ (-N : ℤ) * a, (k a + (N : ℤ)).toNat))
  have hs : (B.val.map ev₀).charpoly.roots = s.map Prod.fst := by
    simp [hB, s, r, Multiset.map_map]
  have h (p : ℂ × ℕ) (hp : p ∈ s) :
      ‖(q : ℂ)‖ < ‖(q : ℂ) ^ p.2 * p.1‖ ∧ ‖(q : ℂ) ^ p.2 * p.1‖ ≤ 1 := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact zero_notMem_eval_roots A ha
    have haN : (-k a).toNat ≤ N :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x ↦ (-k x).toNat) ha)
    have hcast : ((k a + (N : ℤ)).toNat : ℤ) = k a + (N : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    simp only [← zpow_natCast, hcast, ← mul_assoc, ← zpow_add₀ q.ne_zero, add_neg_cancel_right]
    exact hk a ha₀
  obtain ⟨H, D, hH, hD⟩ := exists_shear_of_root_powers B q s hs h
  exact ⟨H * G, D, gauge_trans q hG hH, hD⟩

end Matrix.GeneralLinearGroup
