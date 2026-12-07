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
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Coordinate
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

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

/-- The parameter of the holomorphic stalk in the standard chart on the complex line. -/
private def parameter : 𝒪 :=
  (chartAt ℂ (0 : ℂ)).holomorphicCoordinateGerm (chart_mem_maximalAtlas 0) 0
    (mem_chart_source ℂ 0)

private theorem parameter_dvd_iff (s : 𝒪) : parameter ∣ s ↔ ev₀ s = 0 :=
  (chartAt ℂ (0 : ℂ)).holomorphicCoordinateGerm_dvd_iff_eval_eq_zero _
    _ (mem_chart_source ℂ 0) s

private theorem toMeromorphicGerms_parameter :
    ι₀ parameter = meromorphicGerms.coordinate 0 := by
  apply Subtype.ext
  rw [coe_toMeromorphicGerms, meromorphicGerms.coe_coordinate, parameter,
    OpenPartialHomeomorph.holomorphicCoordinateGerm_def]
  apply toFilterGerm_germ
  intro z
  rw [OpenPartialHomeomorph.holomorphicCoordinateSection_apply]
  simp [chartAt_self_eq]

/-- The constant functions as elements of the holomorphic stalk. -/
private def constant : ℂ →+* 𝒪 :=
  (ConcreteCategory.hom ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.germ ⊤ (0 : ℂ)
    trivial)).comp (algebraMap ℂ _)

private theorem toFilterGerm_constant {l : Filter ℂ} (hl : l ≤ 𝓝 (0 : ℂ)) (c : ℂ) :
    toFilterGerm 𝓘(ℂ) ℂ 0 l hl (constant c) = (fun _ ↦ c : ℂ → ℂ) :=
  toFilterGerm_germ hl trivial _ _ fun _ ↦ algebraMap_apply _ c _

private theorem toMeromorphicGerms_constant (c : ℂ) :
    ι₀ (constant c) = algebraMap ℂ K c := by
  apply Subtype.ext
  rw [coe_toMeromorphicGerms, meromorphicGerms.coe_algebraMap]
  exact toFilterGerm_constant nhdsWithin_le_nhds c

private theorem eval_constant (c : ℂ) : ev₀ (constant c) = c :=
  eval_eq_of_toFilterGerm_eq (toFilterGerm_constant le_rfl c)

private theorem rescale_map_constant (q : ℂˣ) :
    (σ₀ q).comp ((ι₀).comp constant) = (ι₀).comp constant := by
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply, toMeromorphicGerms_constant]
  exact (meromorphicGerms.rescale q).commutes c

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
      ((map constant P * A * (map constant P)⁻¹).val.map ev₀) j i =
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
  have hp : P.val *ᵥ v = Pi.single i 1 := hP
  have hinv : P⁻¹.val *ᵥ Pi.single i 1 = v := by
    rw [← hp, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hcomp : (ev₀).comp constant = RingHom.id ℂ := RingHom.ext eval_constant
  have hred : map ev₀ (map constant P) = P := by
    rw [← map_comp_apply, ← map_comp, hcomp, map_id, MonoidHom.id_apply]
  refine ⟨P, i, fun j ↦ ?_⟩
  have hval : (map constant P * A * (map constant P)⁻¹).val.map ev₀ =
      P.val * C * P⁻¹.val := by
    rw [← val_map_apply, map_mul, map_mul, map_inv, hred]
    rfl
  have hcol : (P.val * C * P⁻¹.val) *ᵥ Pi.single i 1 = a • Pi.single i 1 := by
    have hev : C *ᵥ v = a • v := hv.apply_eq_smul
    rw [← mulVec_mulVec, hinv, ← mulVec_mulVec, hev, mulVec_smul, hp]
  rw [hval]
  simpa only [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_one, mul_zero, mul_ite, eq_comm] using congrFun hcol j

private theorem shear_roots {C D : Matrix ι ι ℂ} {i : ι} {a b : ℂ}
    (hC : ∀ j, C j i = if j = i then a else 0)
    (hD : ∀ j, D i j = if j = i then b else 0)
    (hCD : ∀ j k, j ≠ i → k ≠ i → D j k = C j k) :
    ∃ s : Multiset ℂ, C.charpoly.roots = a ::ₘ s ∧ D.charpoly.roots = b ::ₘ s := by
  classical
  let e := Equiv.sumCompl (fun j : ι ↦ j = i)
  let T := C.submatrix (fun j : {j // j ≠ i} ↦ j.val) (fun j : {j // j ≠ i} ↦ j.val)
  let : Unique {j : ι // j = i} :=
    { default := ⟨i, rfl⟩
      uniq := fun j ↦ Subtype.ext j.property }
  have hC' : Matrix.reindex e.symm e.symm C =
      fromBlocks (diagonal fun _ ↦ a) (C.submatrix Subtype.val Subtype.val) 0 T := by
    ext (j | j) (k | k)
    · simp [e, hC, k.property, Subsingleton.elim j k]
    · simp [e]
    · simp [e, hC, k.property, j.property]
    · simp [e, T]
  have hD' : Matrix.reindex e.symm e.symm D =
      fromBlocks (diagonal fun _ ↦ b) 0 (D.submatrix Subtype.val Subtype.val) T := by
    ext (j | j) (k | k)
    · simp [e, hD, k.property, Subsingleton.elim j k]
    · simp [e, hD, j.property, k.property]
    · simp [e]
    · simp [e, T, hCD _ _ j.property k.property]
  have hCp : C.charpoly = (X - Polynomial.C a) * T.charpoly := by
    rw [← charpoly_reindex e.symm, hC', charpoly_fromBlocks_zero₂₁, charpoly_diagonal]
    simp
  have hDp : D.charpoly = (X - Polynomial.C b) * T.charpoly := by
    rw [← charpoly_reindex e.symm, hD', charpoly_fromBlocks_zero₁₂, charpoly_diagonal]
    simp
  refine ⟨T.charpoly.roots, ?_, ?_⟩
  · rw [hCp, roots_mul (hCp ▸ (charpoly_monic C).ne_zero), roots_X_sub_C]
    rfl
  · rw [hDp, roots_mul (hDp ▸ (charpoly_monic D).ne_zero), roots_X_sub_C]
    rfl

private theorem exists_coordinate_shear (A : GL ι 𝒪) (q : ℂˣ) (i : ι) (a : ℂ)
    (hi : ∀ j, (A.val.map ev₀) j i = if j = i then a else 0) :
    ∃ (G : GL ι K) (B : GL ι 𝒪) (s : Multiset ℂ),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        (A.val.map ev₀).charpoly.roots = a ::ₘ s ∧
        (B.val.map ev₀).charpoly.roots = ((q : ℂ) * a) ::ₘ s := by
  classical
  choose v hv using fun j (hj : j ≠ i) ↦
    (parameter_dvd_iff (A.val j i)).mpr (by simpa [hj] using hi j)
  let d : ι → Kˣ := fun j ↦
    if j = i then Units.mk0 _ (meromorphicGerms.coordinate_ne_zero (0 : ℂ)) else 1
  let G := diagGL d
  let B : Matrix ι ι 𝒪 := of fun j k ↦
    if hj : j = i then
      if k = i then constant q * A.val j k else constant q * parameter * A.val j k
    else if k = i then v j hj else A.val j k
  have he : ev₀ parameter = 0 := (parameter_dvd_iff _).mp dvd_rfl
  have hB (j : ι) : (B.map ev₀) i j = if j = i then (q : ℂ) * a else 0 := by
    have hii : ev₀ (A.val i i) = a := by simpa using hi i
    by_cases hj : j = i <;> simp [B, hj, he, eval_constant, hii]
  obtain ⟨s, hsA, hsB⟩ := shear_roots hi hB (by
    intro j k hj hk
    simp [B, hj, hk])
  have hzero : (0 : ℂ) ∉ (B.map ev₀).charpoly.roots := by
    have hs₀ := zero_notMem_eval_roots A
    rw [hsA, Multiset.mem_cons, not_or] at hs₀
    simpa [hsB, Multiset.mem_cons, mul_eq_zero, q.ne_zero, eq_comm] using hs₀
  obtain ⟨U, hU⟩ := exists_gl_of_zero_notMem_eval_roots B hzero
  refine ⟨G, U, s, ?_, hsA, hU ▸ hsB⟩
  have hd : (σ₀ q) (ι₀ parameter) = ι₀ (constant q * parameter) := by
    simp [toMeromorphicGerms_parameter, toMeromorphicGerms_constant]
  have hentry (j k : ι) :
      (σ₀ q) (d j : K) * ι₀ (A.val j k) = ι₀ (B j k) * (d k : K) := by
    by_cases hj : j = i <;> by_cases hk : k = i
    · simp only [B, d, of_apply, hj, hk, dite_true, ite_true, Units.val_mk0,
        ← toMeromorphicGerms_parameter, hd, map_mul]
      ac_rfl
    · simp only [B, d, of_apply, hj, hk, dite_true, ite_true, ite_false, Units.val_mk0,
        Units.val_one, ← toMeromorphicGerms_parameter, hd, mul_one, map_mul]
    · subst k
      simp only [B, d, of_apply, hj, dite_false, ite_false, ite_true, Units.val_one, Units.val_mk0,
        map_one, one_mul, hv j hj, map_mul, toMeromorphicGerms_parameter]
      exact mul_comm _ _
    · simp only [B, d, of_apply, hj, hk, dite_false, ite_false, Units.val_one, map_one,
        one_mul, mul_one]
  apply Units.ext
  simp only [Units.val_mul, val_map_apply, hU, G, diagGL_coe,
    diagonal_map (map_zero (σ₀ q))]
  ext j k : 1
  simpa only [diagonal_mul, mul_diagonal, Matrix.map_apply] using hentry j k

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
  let P' := map constant P
  let A' := P' * A * P'⁻¹
  obtain ⟨G, B, s, hG, hs, hB⟩ := exists_coordinate_shear A' q i a hi
  refine ⟨G * map ι₀ P', B, s, ?_, ?_, hB⟩
  · have hP : map (σ₀ q) (map ι₀ P') = map ι₀ P' := by
      simp only [P', ← map_comp_apply, ← map_comp, rescale_map_constant]
    have hA : map ι₀ P' * map ι₀ A = map ι₀ A' * map ι₀ P' := by
      simp [A', mul_assoc]
    rw [map_mul, hP, mul_assoc, hA, ← mul_assoc, hG, mul_assoc]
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
  let c := Units.map (constant : ℂ →* 𝒪) q
  refine ⟨scalar ι (z ^ m), scalar ι (c ^ m) * A, ?_, ?_⟩
  · have hz : Units.map (σ₀ q : K →* K) z = Units.map (ι₀ : 𝒪 →* K) c * z := by
      apply Units.ext
      simp [z, c, toMeromorphicGerms_constant]
    have hm : Units.map (σ₀ q : K →* K) (z ^ m) =
        Units.map (ι₀ : 𝒪 →* K) (c ^ m) * z ^ m := by
      simp only [map_zpow, hz, mul_zpow]
    have hg : map (σ₀ q) (scalar ι (z ^ m)) =
        map ι₀ (scalar ι (c ^ m)) * scalar ι (z ^ m) := by
      rw [map_scalar, map_scalar, ← map_mul]
      exact congrArg (scalar ι) hm
    rw [hg, mul_assoc, scalar_commute (z ^ m), ← mul_assoc, ← map_mul]
  · have hc : Units.map (ev₀ : 𝒪 →* ℂ) c = q := Units.ext (eval_constant _)
    have hcm : map ev₀ (scalar ι (c ^ m)) = scalar ι (q ^ m) := by
      rw [map_scalar]
      exact congrArg (scalar ι) ((map_zpow (Units.map (ev₀ : 𝒪 →* ℂ)) c m).trans
        (congrArg (· ^ m) hc))
    have hmat : (scalar ι (c ^ m) * A).val.map ev₀ = ((q : ℂ) ^ m) • (A.val.map ev₀) := by
      rw [← val_map_apply, map_mul, hcm, Units.val_mul, coe_scalar, Matrix.scalar_apply,
        ← smul_eq_diagonal_mul, Units.val_zpow_eq_zpow_val, val_map_apply]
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
      exact ⟨H * G, D, by rw [map_mul, mul_assoc, hG, ← mul_assoc, hH, mul_assoc], hD⟩

/-- A holomorphically invertible q-difference system admits a meromorphic gauge to a
holomorphically invertible system whose constant term has characteristic roots in
`‖q‖ < ‖a‖ ≤ 1`. The construction permits repeated eigenvalues and nontrivial Jordan blocks. -/
theorem exists_shear_charpoly_roots_mem_annulus
    (A : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))) (q : ℂˣ)
    (hq : ‖(q : ℂ)‖ < 1) :
    ∃ (G : GL ι K) (B : GL ι ↑((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ))),
      map (σ₀ q) G * map ι₀ A = map ι₀ B * G ∧
        ∀ a ∈ (B.val.map ev₀).charpoly.roots, ‖(q : ℂ)‖ < ‖a‖ ∧ ‖a‖ ≤ 1 := by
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
    rw [hB, Multiset.map_map]
    rfl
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
  exact ⟨H * G, D, by rw [map_mul, mul_assoc, hG, ← mul_assoc, hH, mul_assoc], hD⟩

end Matrix.GeneralLinearGroup
